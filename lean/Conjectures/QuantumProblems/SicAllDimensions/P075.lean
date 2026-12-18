import Conjectures.QuantumProblems.SicAllDimensions.P002
import Conjectures.QuantumProblems.SicAllDimensions.P005
import Conjectures.QuantumProblems.SicAllDimensions.P007
import Conjectures.QuantumProblems.SicAllDimensions.P008
import Conjectures.QuantumProblems.SicAllDimensions.P009
import Conjectures.QuantumProblems.SicAllDimensions.P014
import Conjectures.QuantumProblems.SicAllDimensions.P015
import Conjectures.QuantumProblems.SicAllDimensions.P071

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real
open scoped MatrixGroups
namespace SIC
def sfSignExp (d : ℕ) (p : IntPhaseSpace) : ℤ :=
  (d : ℤ) + (1 + (d : ℤ)) * (1 + p 0) * (1 + p 1)
lemma sfSignExp_neg (d : ℕ) (p : IntPhaseSpace) :
    sfSignExp d (-p) = sfSignExp d p - 2 * (1 + (d : ℤ)) * (p 0 + p 1) := by
  simp only [sfSignExp, Pi.neg_apply]
  ring
lemma neg_one_zpow_sfSignExp_neg (d : ℕ) (p : IntPhaseSpace) :
    (-1 : ℂ) ^ sfSignExp d (-p) = (-1 : ℂ) ^ sfSignExp d p := by
  have heven : Even (-(2 * (1 + (d : ℤ)) * (p 0 + p 1))) :=
    ⟨-((1 + (d : ℤ)) * (p 0 + p 1)), by ring⟩
  rw [sfSignExp_neg, sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    heven.neg_one_zpow, mul_one]
namespace AdmissibleTuple
noncomputable def sfPhase (t : AdmissibleTuple) (A : SL(2, ℤ)) (p : IntPhaseSpace) : ℂ :=
  (-1 : ℂ) ^ sfSignExp t.d p *
    Complex.exp (-π * I / 12 * (rademacherInvariant A : ℂ)) *
    (displacementPhase t.d) ^ (-((t.conductorRatio : ℤ) * t.Q.eval (p 0) (p 1)))
lemma sfPhase_neg (t : AdmissibleTuple) (A : SL(2, ℤ)) (p : IntPhaseSpace) :
    t.sfPhase A (-p) = t.sfPhase A p := by
  simp only [sfPhase, Pi.neg_apply, neg_one_zpow_sfSignExp_neg, BinaryQF.eval_neg]
lemma sfPhase_ne_zero (t : AdmissibleTuple) (A : SL(2, ℤ)) (p : IntPhaseSpace) :
    t.sfPhase A p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
    (zpow_ne_zero _ (displacementPhase_ne_zero t.d))
lemma sfPhase_zero (t : AdmissibleTuple) (A : SL(2, ℤ)) :
    t.sfPhase A 0 = -Complex.exp (-π * I / 12 * (rademacherInvariant A : ℂ)) := by
  have hsign : sfSignExp t.d 0 = 2 * (t.d : ℤ) + 1 := by
    simp only [sfSignExp, Pi.zero_apply]
    ring
  have hodd : (-1 : ℂ) ^ (2 * (t.d : ℤ) + 1) = -1 :=
    (Odd.neg_one_zpow ⟨t.d, rfl⟩)
  simp only [sfPhase, hsign, hodd, Pi.zero_apply, BinaryQF.eval, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, neg_zero, zpow_zero, mul_one, neg_mul,
    one_mul]
private lemma transport_parity (D A B C p0 p1 q0 q1 : ℤ) (hb : Even D → Odd B) :
    Even ((D + 1) *
      (D * (q0 * (1 + p1) + q1 * (1 + p0) + D * (q0 * q1))
        - (A * (q0 * (2 * p0 + D * q0)) + B * (q0 * p1 + q1 * p0 + D * (q0 * q1)) +
            C * (q1 * (2 * p1 + D * q1)))
        - (q1 * p0 - q0 * p1))) := by
  rcases Int.even_or_odd D with hD | hD
  · obtain ⟨o, rfl⟩ := hb hD
    obtain ⟨e, rfl⟩ := hD
    exact Even.mul_left ⟨e * (q0 * (1 + p1) + q1 * (1 + p0) + (e + e) * (q0 * q1))
      - A * (q0 * (p0 + e * q0)) - o * (q0 * p1 + q1 * p0) - e * (2 * o + 1) * (q0 * q1)
      - C * (q1 * (p1 + e * q1)) - q1 * p0, by ring⟩ _
  · exact hD.add_one.mul_right _
private lemma transport_sign_collapse (d : ℕ) [NeZero d] (X Y Z : ℤ)
    (h : Even (((d : ℤ) + 1) * ((d : ℤ) * Y - X - Z))) :
    (-1 : ℂ) ^ (((d : ℤ) + 1) * ((d : ℤ) * Y)) * displacementPhase d ^ (-((d : ℤ) * X)) =
      displacementPhase d ^ ((d : ℤ) * Z) := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  rw [show (-((d : ℤ) * X)) = (d : ℤ) * (-X) by ring,
    displacementPhase_zpow_d_mul, displacementPhase_zpow_d_mul, ← zpow_add₀ hne,
    show ((d : ℤ) + 1) * ((d : ℤ) * Y) + ((d + 1 : ℕ) : ℤ) * (-X) =
        ((d + 1 : ℕ) : ℤ) * Z + ((d : ℤ) + 1) * ((d : ℤ) * Y - X - Z) by push_cast; ring,
    zpow_add₀ hne, h.neg_one_zpow, mul_one]
private lemma exists_transport_exponents (t : AdmissibleTuple) {p p' : IntPhaseSpace}
    (hmod : intPhaseSpaceMod t.d p' = intPhaseSpaceMod t.d p) :
    ∃ X Y Z : ℤ,
      sfSignExp t.d p' = sfSignExp t.d p + ((t.d : ℤ) + 1) * ((t.d : ℤ) * Y) ∧
      (t.conductorRatio : ℤ) * t.Q.eval (p' 0) (p' 1) =
        (t.conductorRatio : ℤ) * t.Q.eval (p 0) (p 1) + (t.d : ℤ) * X ∧
      intSymplecticForm p' p = (t.d : ℤ) * Z ∧
      Even (((t.d : ℤ) + 1) * ((t.d : ℤ) * Y - X - Z)) := by
  have hshift : ∀ i, ∃ m : ℤ, p' i = p i + (t.d : ℤ) * m := fun i => by
    obtain ⟨m, hm⟩ := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun hmod i)).dvd
    exact ⟨-m, by linarith⟩
  obtain ⟨q0, hq0⟩ := hshift 0
  obtain ⟨q1, hq1⟩ := hshift 1
  refine ⟨_, _, _, ?_, ?_, ?_,
    transport_parity (t.d : ℤ) ((t.conductorRatio : ℤ) * t.Q.a) ((t.conductorRatio : ℤ) * t.Q.b)
      ((t.conductorRatio : ℤ) * t.Q.c) (p 0) (p 1) q0 q1
      (fun h => (t.odd_gridScaledForm_of_even_d (by exact_mod_cast h)).2.1)⟩
  · simp only [sfSignExp, hq0, hq1]; ring
  · simp only [BinaryQF.eval, hq0, hq1]; ring
  · simp only [intSymplecticForm, hq0, hq1]; ring
lemma sfPhase_transport (t : AdmissibleTuple) (A : SL(2, ℤ)) (p p' : IntPhaseSpace)
    (hmod : intPhaseSpaceMod t.d p' = intPhaseSpaceMod t.d p) :
    t.sfPhase A p' = displacementPhase t.d ^ intSymplecticForm p' p * t.sfPhase A p := by
  obtain ⟨X, Y, Z, hE, hF, hS, hpar⟩ := t.exists_transport_exponents hmod
  rw [sfPhase, sfPhase, hE, hS, hF, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add,
    zpow_add₀ (displacementPhase_ne_zero t.d), ← transport_sign_collapse t.d X Y Z hpar]
  ring
end AdmissibleTuple
namespace RankOneAdmissibleTuple
noncomputable def sfPhase (t : RankOneAdmissibleTuple)
    (A : SL(2, ℤ)) (p : IntPhaseSpace) : ℂ :=
  t.toAdmissibleTuple.sfPhase A p
lemma sfPhase_of_conductorRatio_eq_one (t : RankOneAdmissibleTuple)
    (h : t.conductorRatio = 1) (A : SL(2, ℤ)) (p : IntPhaseSpace) :
    sfPhase t A p =
      (-1 : ℂ) ^ sfSignExp t.d p *
        Complex.exp (-π * I / 12 * (rademacherInvariant A : ℂ)) *
        (displacementPhase t.d) ^ (-t.Q.eval (p 0) (p 1)) := by
  simp only [sfPhase, AdmissibleTuple.sfPhase, toAdmissibleTuple_conductorRatio, h,
    Nat.cast_one, one_mul, toAdmissibleTuple_d, toAdmissibleTuple_Q]
lemma sfPhase_toAdmissibleTuple (t : RankOneAdmissibleTuple) (A : SL(2, ℤ)) (p : IntPhaseSpace) :
    t.toAdmissibleTuple.sfPhase A p = sfPhase t A p := rfl
end RankOneAdmissibleTuple
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
abbrev GhostTwist (d : ℕ) := GL (Fin 2) (ZMod (dbar d))
def IsGhostTwistLift {d : ℕ} (G : (Matrix (Fin 2) (Fin 2) ℤ))
    (g : GhostTwist d) : Prop :=
  G.map (Int.castRingHom (ZMod (dbar d))) =
    (g : (Matrix (Fin 2) (Fin 2) (ZMod (dbar d))))
def GhostTwist.integerLift {d : ℕ} (g : GhostTwist d) :
    (Matrix (Fin 2) (Fin 2) ℤ) :=
  fun i j ↦ (g i j).valMinAbs
theorem GhostTwist.integerLift_isLift {d : ℕ} (g : GhostTwist d) :
    IsGhostTwistLift g.integerLift g := by
  ext i j
  simp [GhostTwist.integerLift, Matrix.map_apply]
theorem IsGhostTwistLift.det_isCoprime {d : ℕ} {G : (Matrix (Fin 2) (Fin 2) ℤ)}
    {g : GhostTwist d} (hG : IsGhostTwistLift G g) :
    IsCoprime G.det (dbar d : ℤ) := by
  have hgdet : IsUnit
      ((g : (Matrix (Fin 2) (Fin 2) (ZMod (dbar d)))).det) :=
    ((g : (Matrix (Fin 2) (Fin 2) (ZMod (dbar d)))).isUnit_iff_isUnit_det).mp g.isUnit
  have hdet : IsUnit (G.det : ZMod (dbar d)) := by
    change IsUnit ((Int.castRingHom (ZMod (dbar d))) G.det)
    rw [(Int.castRingHom (ZMod (dbar d))).map_det]
    change IsUnit (G.map (Int.castRingHom (ZMod (dbar d)))).det
    rwa [hG]
  exact ((ZMod.coe_int_isUnit_iff_isCoprime G.det (dbar d)).mp hdet).symm
structure GhostOverlapData (d : ℕ) where
  normalized : PhaseSpaceMod (dbar d) → ℝ
  reciprocal : ∀ p : IntPhaseSpace, intPhaseSpaceMod d p ≠ 0 →
    normalized (intPhaseSpaceMod (dbar d) p) * normalized (intPhaseSpaceMod (dbar d) (-p)) = 1
def GhostOverlapData.integerPullback {d : ℕ} (v : GhostOverlapData d) :
    IntPhaseSpace → ℂ :=
  fun p ↦ v.normalized (intPhaseSpaceMod (dbar d) p)
structure GhostFiducialData (d : ℕ) where
  overlaps : GhostOverlapData d
  twist : GhostTwist d
def GhostFiducialData.twistedIndex {d : ℕ} (s : GhostFiducialData d)
    (p : IntPhaseSpace) : PhaseSpaceMod (dbar d) :=
  Matrix.mulVec (s.twist : (Matrix (Fin 2) (Fin 2) (ZMod (dbar d))))
    (intPhaseSpaceMod (dbar d) p)
def IsGhostOverlapQuasiperiodic (d : ℕ) [NeZero d] (v : IntPhaseSpace → ℂ) : Prop :=
  ∀ p p', intPhaseSpaceMod d p' = intPhaseSpaceMod d p →
    intPhaseSpaceMod d p ≠ 0 →
      v p' = (displacementPhase d) ^ intSymplecticForm p' p * v p
theorem IsGhostTwistLift.intPhaseSpaceMod_mulVec {d : ℕ}
    {G : (Matrix (Fin 2) (Fin 2) ℤ)} {g : GhostTwist d} (hG : IsGhostTwistLift G g)
    (p : IntPhaseSpace) :
    intPhaseSpaceMod (dbar d) (Matrix.mulVec G p) =
      Matrix.mulVec (g : (Matrix (Fin 2) (Fin 2) (ZMod (dbar d))))
        (intPhaseSpaceMod (dbar d) p) := by
  rw [intPhaseSpaceMod_matrix_mulVec, hG]
theorem IsGhostTwistLift.intPhaseSpaceMod_mulVec_eq_twistedIndex {d : ℕ}
    (s : GhostFiducialData d) {G : (Matrix (Fin 2) (Fin 2) ℤ)}
    (hG : IsGhostTwistLift G s.twist) (p : IntPhaseSpace) :
    intPhaseSpaceMod (dbar d) (Matrix.mulVec G p) = s.twistedIndex p := by
  rw [GhostFiducialData.twistedIndex, hG.intPhaseSpaceMod_mulVec]
theorem IsGhostTwistLift.intPhaseSpaceMod_mulVec_eq_of_lifts {d : ℕ}
    {G H : (Matrix (Fin 2) (Fin 2) ℤ)} {g : GhostTwist d}
    (hG : IsGhostTwistLift G g) (hH : IsGhostTwistLift H g)
    (p : IntPhaseSpace) :
    intPhaseSpaceMod (dbar d) (Matrix.mulVec G p) =
      intPhaseSpaceMod (dbar d) (Matrix.mulVec H p) :=
  (hG.intPhaseSpaceMod_mulVec p).trans (hH.intPhaseSpaceMod_mulVec p).symm
theorem IsGhostOverlapQuasiperiodic.eq_of_dbar_eq
    {d : ℕ} [NeZero d] {v : IntPhaseSpace → ℂ}
    (hv : IsGhostOverlapQuasiperiodic d v) {p p' : IntPhaseSpace}
    (hmod : intPhaseSpaceMod (dbar d) p' = intPhaseSpaceMod (dbar d) p)
    (hp : intPhaseSpaceMod d p ≠ 0) :
    v p' = v p := by
  rw [hv p p' (intPhaseSpaceMod_eq_of_dbar_eq hmod) hp]
  have hdvd : (dbar d : ℤ) ∣ intSymplecticForm p' p :=
    dvd_intSymplecticForm_of_mod_eq hmod
  rw [displacementPhase_zpow_eq_one_of_dbar_dvd hdvd, one_mul]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma dbar_dvd_det_sub_one_mul_symplectic {d : ℕ}
    {p p' : IntPhaseSpace} (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p)
    (a : ℤ) (ha : IsCoprime a (dbar d : ℤ)) :
    (dbar d : ℤ) ∣ (a - 1) * intSymplecticForm p' p := by
  obtain ⟨s, hs⟩ := dvd_intSymplecticForm_of_mod_eq h
  by_cases hd : d % 2 = 1
  · rw [dbar, ite_eq_left hd]
    refine ⟨(a - 1) * s, ?_⟩
    rw [hs]
    ring
  · have hc : IsCoprime a ((2 : ℤ) * (d : ℤ)) := by
      simpa only [dbar, ite_eq_right hd, Nat.cast_mul, Nat.cast_ofNat] using ha
    have haodd : Odd a := Int.isCoprime_two_right.mp hc.of_mul_right_left
    obtain ⟨k, hk⟩ := haodd
    rw [dbar, ite_eq_right hd]
    refine ⟨k * s, ?_⟩
    rw [hs, hk]
    push_cast
    ring
noncomputable def rawTwistedNormalizedGhostSummand {d : ℕ} [NeZero d]
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (v : IntPhaseSpace → ℂ) (p : IntPhaseSpace) :
    (Matrix (Fin d) (Fin d) ℂ) :=
  v (Matrix.mulVec G p) • integerDisplacement d p
theorem IsGhostOverlapQuasiperiodic.eq_matrix_mulVec_of_isLift
    {d : ℕ} [NeZero d] {v : IntPhaseSpace → ℂ}
    (hv : IsGhostOverlapQuasiperiodic d v)
    {G H : (Matrix (Fin 2) (Fin 2) ℤ)} {g : GhostTwist d}
    (hG : IsGhostTwistLift G g) (hH : IsGhostTwistLift H g)
    {p : IntPhaseSpace} (hp : intPhaseSpaceMod d p ≠ 0) :
    v (Matrix.mulVec G p) = v (Matrix.mulVec H p) := by
  have hbar := hG.intPhaseSpaceMod_mulVec_eq_of_lifts hH p
  have hd := intPhaseSpaceMod_eq_of_dbar_eq hbar
  have hGne := intPhaseSpaceMod_matrix_mulVec_ne_zero G hG.det_isCoprime hp
  have hv' := hv (Matrix.mulVec G p) (Matrix.mulVec H p) hd.symm hGne
  rw [hv']
  have hphase : displacementPhase d ^ intSymplecticForm (Matrix.mulVec H p)
      (Matrix.mulVec G p) = 1 :=
    displacementPhase_zpow_eq_one_of_dbar_dvd (dvd_intSymplecticForm_of_mod_eq hbar.symm)
  rw [hphase, one_mul]
theorem IsGhostOverlapQuasiperiodic.rawTwistedNormalizedGhostSummand_respectsResidues
    {d : ℕ} [NeZero d] {v : IntPhaseSpace → ℂ} (hv : IsGhostOverlapQuasiperiodic d v)
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (dbar d : ℤ)) :
    RespectsPhaseSpaceResiduesAwayFromZero d
      (rawTwistedNormalizedGhostSummand (d := d) G v) := by
  intro p p' hpp' hp
  have hGpp' := intPhaseSpaceMod_matrix_mulVec_eq G hpp'
  have hGp := intPhaseSpaceMod_matrix_mulVec_ne_zero G hG hp
  simp only [rawTwistedNormalizedGhostSummand]
  change v (Matrix.mulVec G p') • integerDisplacement d p' =
    v (Matrix.mulVec G p) • integerDisplacement d p
  rw [hv (Matrix.mulVec G p) (Matrix.mulVec G p') hGpp' hGp]
  rw [intSymplecticForm_matrix_mulVec]
  rw [integerDisplacement_change_representative hpp', smul_smul]
  have hphase : (displacementPhase d) ^
      ((G.det - 1) * intSymplecticForm p' p) = 1 := by
    obtain ⟨k, hk⟩ := dbar_dvd_det_sub_one_mul_symplectic hpp' G.det hG
    rw [hk, zpow_mul, zpow_natCast, displacementPhase_pow_dbar, one_zpow]
  congr 1
  calc
    ((displacementPhase d) ^ (G.det * intSymplecticForm p' p) *
        v (Matrix.mulVec G p)) *
        (displacementPhase d) ^ (-intSymplecticForm p' p) =
        ((displacementPhase d) ^ (G.det * intSymplecticForm p' p) *
          (displacementPhase d) ^ (-intSymplecticForm p' p)) *
          v (Matrix.mulVec G p) := by ring
    _ = (displacementPhase d) ^ ((G.det - 1) * intSymplecticForm p' p) *
          v (Matrix.mulVec G p) := by
      rw [← zpow_add₀ (by simp [displacementPhase])]
      congr 2
      ring
    _ = v (Matrix.mulVec G p) := by rw [hphase, one_mul]
theorem IsGhostOverlapQuasiperiodic.rawTwistedNormalizedGhostSummand_eq
    {d : ℕ} [NeZero d] {v : IntPhaseSpace → ℂ} (hv : IsGhostOverlapQuasiperiodic d v)
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (dbar d : ℤ))
    {p p' : IntPhaseSpace} (hpp' : intPhaseSpaceMod d p' = intPhaseSpaceMod d p)
    (hp : intPhaseSpaceMod d p ≠ 0) :
    rawTwistedNormalizedGhostSummand (d := d) G v p' =
      rawTwistedNormalizedGhostSummand (d := d) G v p :=
  hv.rawTwistedNormalizedGhostSummand_respectsResidues G hG p p' hpp' hp
noncomputable def rawGhostOverlap (d r : ℕ) (v : IntPhaseSpace → ℂ)
    (p : IntPhaseSpace) : ℂ :=
  if intPhaseSpaceMod d p = 0 then r
  else Real.sqrt ((r * (d - r) : ℝ) / (d ^ 2 - 1)) * v p
noncomputable def rawTwistedGhostSummand {d : ℕ} [NeZero d] (r : ℕ)
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (v : IntPhaseSpace → ℂ) (p : IntPhaseSpace) :
    (Matrix (Fin d) (Fin d) ℂ) :=
  rawGhostOverlap d r v (Matrix.mulVec G p) • integerDisplacement d p
theorem IsGhostOverlapQuasiperiodic.rawGhostOverlap_matrix_mulVec_eq_of_isLift
    {d : ℕ} [NeZero d] {v : IntPhaseSpace → ℂ}
    (hv : IsGhostOverlapQuasiperiodic d v) (r : ℕ)
    {G H : (Matrix (Fin 2) (Fin 2) ℤ)} {g : GhostTwist d}
    (hG : IsGhostTwistLift G g) (hH : IsGhostTwistLift H g)
    {p : IntPhaseSpace} (hp : intPhaseSpaceMod d p ≠ 0) :
    rawGhostOverlap d r v (Matrix.mulVec G p) =
      rawGhostOverlap d r v (Matrix.mulVec H p) := by
  have hGne := intPhaseSpaceMod_matrix_mulVec_ne_zero G hG.det_isCoprime hp
  have hHne := intPhaseSpaceMod_matrix_mulVec_ne_zero H hH.det_isCoprime hp
  unfold rawGhostOverlap
  rw [ite_eq_right hGne, ite_eq_right hHne,
    hv.eq_matrix_mulVec_of_isLift hG hH hp]
theorem IsGhostOverlapQuasiperiodic.rawTwistedGhostSummand_eq_of_isLift
    {d : ℕ} [NeZero d] {v : IntPhaseSpace → ℂ}
    (hv : IsGhostOverlapQuasiperiodic d v) (r : ℕ)
    {G H : (Matrix (Fin 2) (Fin 2) ℤ)} {g : GhostTwist d}
    (hG : IsGhostTwistLift G g) (hH : IsGhostTwistLift H g)
    {p : IntPhaseSpace} (hp : intPhaseSpaceMod d p ≠ 0) :
    rawTwistedGhostSummand (d := d) r G v p =
      rawTwistedGhostSummand (d := d) r H v p := by
  simp only [rawTwistedGhostSummand]
  rw [hv.rawGhostOverlap_matrix_mulVec_eq_of_isLift r hG hH hp]
theorem IsGhostOverlapQuasiperiodic.rawTwistedGhostSummand_respectsResidues
    {d : ℕ} [NeZero d] {v : IntPhaseSpace → ℂ} (hv : IsGhostOverlapQuasiperiodic d v)
    (r : ℕ) (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (dbar d : ℤ)) :
    RespectsPhaseSpaceResiduesAwayFromZero d
      (rawTwistedGhostSummand (d := d) r G v) := by
  intro p p' hpp' hp
  have hp' : intPhaseSpaceMod d p' ≠ 0 := by rwa [hpp']
  have hGp := intPhaseSpaceMod_matrix_mulVec_ne_zero G hG hp
  have hGp' := intPhaseSpaceMod_matrix_mulVec_ne_zero G hG hp'
  have hnorm := hv.rawTwistedNormalizedGhostSummand_respectsResidues G hG
    p p' hpp' hp
  simp only [rawTwistedNormalizedGhostSummand] at hnorm
  unfold rawTwistedGhostSummand rawGhostOverlap
  rw [ite_eq_right hGp', ite_eq_right hGp]
  simpa only [mul_smul] using congrArg
    (fun M : (Matrix (Fin d) (Fin d) ℂ) ↦
      (Real.sqrt ((r * (d - r) : ℝ) / (d ^ 2 - 1)) : ℂ) • M) hnorm
theorem IsGhostOverlapQuasiperiodic.sum_rawTwistedGhostSummand_eq
    {d : ℕ} [NeZero d] {v : IntPhaseSpace → ℂ} (hv : IsGhostOverlapQuasiperiodic d v)
    (r : ℕ) (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (dbar d : ℤ))
    (I J : PhaseSpaceTransversal d) :
    (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
      rawTwistedGhostSummand (d := d) r G v (I.repr q)) =
      ∑ q : PhaseSpaceMod d, if q = 0 then 0 else
        rawTwistedGhostSummand (d := d) r G v (J.repr q) :=
  sum_transversal_eq_of_respectsResidues _
    (hv.rawTwistedGhostSummand_respectsResidues r G hG) I J
theorem IsGhostOverlapQuasiperiodic.sum_rawTwistedGhostSummand_eq_of_isLift
    {d : ℕ} [NeZero d] {v : IntPhaseSpace → ℂ}
    (hv : IsGhostOverlapQuasiperiodic d v) (r : ℕ)
    {G H : (Matrix (Fin 2) (Fin 2) ℤ)} {g : GhostTwist d}
    (hG : IsGhostTwistLift G g) (hH : IsGhostTwistLift H g)
    (I : PhaseSpaceTransversal d) :
    (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
      rawTwistedGhostSummand (d := d) r G v (I.repr q)) =
      ∑ q : PhaseSpaceMod d, if q = 0 then 0 else
        rawTwistedGhostSummand (d := d) r H v (I.repr q) := by
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q = 0
  · simp [hq]
  · rw [ite_eq_right hq, ite_eq_right hq]
    apply hv.rawTwistedGhostSummand_eq_of_isLift r hG hH
    rwa [I.residue_repr]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def GhostFiducialData.normalizedCoefficient {d : ℕ} (s : GhostFiducialData d)
    (p : IntPhaseSpace) : ℂ :=
  s.overlaps.normalized (s.twistedIndex p)
theorem GhostFiducialData.normalizedCoefficient_dbar_periodic {d : ℕ}
    (s : GhostFiducialData d) {p p' : IntPhaseSpace}
    (hmod : intPhaseSpaceMod (dbar d) p' = intPhaseSpaceMod (dbar d) p) :
    s.normalizedCoefficient p' = s.normalizedCoefficient p := by
  simp [GhostFiducialData.normalizedCoefficient, GhostFiducialData.twistedIndex, hmod]
theorem GhostFiducialData.normalizedCoefficient_mul_neg {d : ℕ} [NeZero d]
    (s : GhostFiducialData d) (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p ≠ 0) :
    s.normalizedCoefficient p * s.normalizedCoefficient (-p) = 1 := by
  let G := s.twist.integerLift
  have hG : IsGhostTwistLift G s.twist := s.twist.integerLift_isLift
  have hpG : intPhaseSpaceMod d (Matrix.mulVec G p) ≠ 0 :=
    intPhaseSpaceMod_matrix_mulVec_ne_zero G hG.det_isCoprime hp
  have hrec := s.overlaps.reciprocal (Matrix.mulVec G p) hpG
  have hGp := hG.intPhaseSpaceMod_mulVec_eq_twistedIndex s p
  have hGneg := hG.intPhaseSpaceMod_mulVec_eq_twistedIndex s (-p)
  have hrecC := congrArg (fun x : ℝ => (x : ℂ)) hrec
  rw [Complex.ofReal_mul, Complex.ofReal_one] at hrecC
  unfold GhostFiducialData.normalizedCoefficient
  rw [← hGp, ← hGneg]
  simpa only [Matrix.mulVec_neg] using hrecC
noncomputable def normalizedGhostSummand {d : ℕ} [NeZero d]
    (s : GhostFiducialData d) (p : IntPhaseSpace) : (Matrix (Fin d) (Fin d) ℂ) :=
  s.overlaps.normalized (s.twistedIndex p) • integerDisplacement d p
def GhostFiducialData.HasRepresentativeIndependentSummand {d : ℕ} [NeZero d]
    (s : GhostFiducialData d) : Prop :=
  RespectsPhaseSpaceResiduesAwayFromZero d (normalizedGhostSummand s)
theorem GhostFiducialData.rawTwistedNormalizedGhostSummand_eq
    {d : ℕ} [NeZero d] (s : GhostFiducialData d)
    {G : (Matrix (Fin 2) (Fin 2) ℤ)} (hG : IsGhostTwistLift G s.twist)
    (p : IntPhaseSpace) :
    rawTwistedNormalizedGhostSummand (d := d) G s.overlaps.integerPullback p =
      normalizedGhostSummand s p := by
  unfold rawTwistedNormalizedGhostSummand GhostOverlapData.integerPullback
    normalizedGhostSummand
  rw [hG.intPhaseSpaceMod_mulVec_eq_twistedIndex]
  ext i j
  simp [Complex.real_smul]
theorem GhostFiducialData.hasRepresentativeIndependentSummand_of_quasiperiodic
    {d : ℕ} [NeZero d] (s : GhostFiducialData d)
    (hs : IsGhostOverlapQuasiperiodic d s.overlaps.integerPullback) :
    s.HasRepresentativeIndependentSummand := by
  let G := s.twist.integerLift
  have hG : IsGhostTwistLift G s.twist := s.twist.integerLift_isLift
  intro p p' hpp' hp
  rw [← s.rawTwistedNormalizedGhostSummand_eq hG,
    ← s.rawTwistedNormalizedGhostSummand_eq hG]
  exact hs.rawTwistedNormalizedGhostSummand_eq G hG.det_isCoprime hpp' hp
noncomputable def ghostFiducialPrefactor (d r : ℕ) : ℝ :=
  Real.sqrt ((r * (d - r) : ℝ) / (d ^ 2 * (d ^ 2 - 1)))
theorem ghostFiducialPrefactor_pos {d r : ℕ} (hr : 0 < r) (hrd : r < d) :
    0 < ghostFiducialPrefactor d r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hrdR : (r : ℝ) < d := by exact_mod_cast hrd
  have hdR : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  apply Real.sqrt_pos.2
  exact div_pos (mul_pos hrR (sub_pos.mpr hrdR))
    (mul_pos (sq_pos_of_pos (lt_trans zero_lt_one hdR)) (by nlinarith))
theorem ghostFiducialPrefactor_eq_div (d r : ℕ) :
    ghostFiducialPrefactor d r = Real.sqrt ((r * (d - r) : ℝ) / ((d : ℝ) ^ 2 - 1)) / d := by
  rw [ghostFiducialPrefactor, mul_comm ((d : ℝ) ^ 2), ← div_div, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg d)]
noncomputable def ghostFiducialMatrix {d : ℕ} [NeZero d] (r : ℕ)
    (s : GhostFiducialData d) (I : PhaseSpaceTransversal d) :
    (Matrix (Fin d) (Fin d) ℂ) :=
  ((r : ℂ) / (d : ℂ)) • (1 : (Matrix (Fin d) (Fin d) ℂ)) +
    ghostFiducialPrefactor d r •
      ∑ q : PhaseSpaceMod d, if q = 0 then 0 else
        s.overlaps.normalized (s.twistedIndex (I.repr q)) •
          integerDisplacement d (I.repr q)
theorem ghostFiducialMatrix_eq_of_transversal {d : ℕ} [NeZero d]
    (r : ℕ) (s : GhostFiducialData d) (hs : s.HasRepresentativeIndependentSummand)
    (I J : PhaseSpaceTransversal d) :
    ghostFiducialMatrix r s I = ghostFiducialMatrix r s J := by
  have hsum := sum_transversal_eq_of_respectsResidues
    (normalizedGhostSummand s) hs I J
  simp only [normalizedGhostSummand] at hsum
  unfold ghostFiducialMatrix
  rw [hsum]
theorem trace_ghostFiducialMatrix {d : ℕ} [NeZero d] (r : ℕ)
    (s : GhostFiducialData d) (I : PhaseSpaceTransversal d) :
    (ghostFiducialMatrix r s I).trace = (r : ℂ) := by
  have hsum :
      (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
        s.overlaps.normalized (s.twistedIndex (I.repr q)) •
          integerDisplacement d (I.repr q)).trace = 0 := by
    rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hq : q = 0
    · simp [hq]
    · rw [ite_eq_right hq, Matrix.trace_smul,
        trace_integerDisplacement_of_mod_ne_zero]
      · simp
      · intro hz
        apply hq
        rw [← I.residue_repr q, hz]
  rw [ghostFiducialMatrix, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_smul, hsum]
  simp [show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d]
lemma rank_eq_of_idempotent_of_trace {d r : ℕ}
    (P : (Matrix (Fin d) (Fin d) ℂ)) (hP : P ^ 2 = P) (htrace : P.trace = (r : ℂ)) :
    P.rank = r := by
  have hcast : (P.rank : ℂ) = (r : ℂ) := by
    rw [← htrace, trace_eq_rank_of_idempotent P hP]
  exact_mod_cast hcast
structure IsGhostFiducialWith {d : ℕ} [NeZero d] (r : ℕ)
    (P : (Matrix (Fin d) (Fin d) ℂ)) (s : GhostFiducialData d) : Prop where
  idempotent : P ^ 2 = P
  rank_eq : P.rank = r
  expansion : ∀ I : PhaseSpaceTransversal d, P = ghostFiducialMatrix r s I
theorem IsGhostFiducialWith.hasRepresentativeIndependentSummand {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s) (hr : 0 < r) (hrd : r < d) :
    s.HasRepresentativeIndependentSummand := by
  classical
  apply respectsResidues_of_sum_transversal_eq
  intro I J
  have hh := (hP.expansion I).symm.trans (hP.expansion J)
  simp only [ghostFiducialMatrix] at hh
  exact smul_right_injective ((Matrix (Fin d) (Fin d) ℂ))
    (ne_of_gt (ghostFiducialPrefactor_pos hr hrd)) (add_left_cancel hh)
theorem IsGhostFiducialWith.normalizedCoefficient_quasiperiodic {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s) (hr : 0 < r) (hrd : r < d) :
    IsGhostOverlapQuasiperiodic d s.normalizedCoefficient := by
  intro p p' hmod hp
  have hh : s.normalizedCoefficient p' • integerDisplacement d p' =
      s.normalizedCoefficient p • integerDisplacement d p := by
    simpa only [normalizedGhostSummand, GhostFiducialData.normalizedCoefficient,
      RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
      hP.hasRepresentativeIndependentSummand hr hrd p p' hmod hp
  rw [integerDisplacement_change_representative hmod, smul_smul] at hh
  have he := smul_left_injective ℂ (integerDisplacement_ne_zero p) hh
  have hn := displacementPhase_ne_zero d
  apply mul_left_injective₀ (zpow_ne_zero _ hn)
  calc
    s.normalizedCoefficient p' * displacementPhase d ^ (-intSymplecticForm p' p) =
        s.normalizedCoefficient p := he
    _ = (displacementPhase d ^ intSymplecticForm p' p * s.normalizedCoefficient p) *
        displacementPhase d ^ (-intSymplecticForm p' p) := by
      rw [mul_right_comm, ← zpow_add₀ hn, add_neg_cancel, zpow_zero, one_mul]
theorem isGhostFiducialWith_of_idempotent {d r : ℕ} [NeZero d]
    (P : (Matrix (Fin d) (Fin d) ℂ)) (s : GhostFiducialData d)
    (hs : s.HasRepresentativeIndependentSummand)
    (hP : P = ghostFiducialMatrix r s (canonicalPhaseSpaceTransversal d))
    (hidempotent : P ^ 2 = P) : IsGhostFiducialWith r P s := by
  have hexpansion : ∀ I : PhaseSpaceTransversal d, P = ghostFiducialMatrix r s I := by
    intro I
    exact hP.trans (ghostFiducialMatrix_eq_of_transversal r s hs _ I)
  have htrace : P.trace = (r : ℂ) := by
    rw [hexpansion (canonicalPhaseSpaceTransversal d), trace_ghostFiducialMatrix]
  exact {
    idempotent := hidempotent
    rank_eq := rank_eq_of_idempotent_of_trace P hidempotent htrace
    expansion := hexpansion
  }
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def shiftZaunerAction (lam : ℤ) (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) (q : IntPhaseSpace) :
    IntPhaseSpace :=
  Matrix.mulVec (lam • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) + Lz) q
def shiftRationalPoint (d : ℕ) (q : IntPhaseSpace) : Fin 2 → ℚ :=
  fun i => (q i : ℚ) / (d : ℚ)
lemma shiftRationalPoint_eq_cons (d : ℕ) (q : IntPhaseSpace) :
    shiftRationalPoint d q = ![(q 0 : ℚ) / d, (q 1 : ℚ) / d] := by
  funext i
  fin_cases i <;> rfl
@[simp]
lemma shiftRationalPoint_zero (d : ℕ) : shiftRationalPoint d 0 = 0 := by
  funext i
  simp [shiftRationalPoint]
lemma shiftRationalPoint_neg (d : ℕ) (q : IntPhaseSpace) :
    shiftRationalPoint d (-q) = -shiftRationalPoint d q := by
  funext i
  simp only [shiftRationalPoint, Pi.neg_apply, Int.cast_neg, neg_div]
lemma shiftRationalPoint_sub (d : ℕ) (q p : IntPhaseSpace) :
    shiftRationalPoint d q - shiftRationalPoint d p = shiftRationalPoint d (q - p) := by
  funext i
  simp only [Pi.sub_apply, shiftRationalPoint]
  push_cast
  ring
lemma exists_intCast_shiftRationalPoint_sub_of_mod_eq (d : ℕ) (hd : 0 < d)
    {p p' : IntPhaseSpace} (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    ∀ i, ∃ m : ℤ,
      (shiftRationalPoint d p' - shiftRationalPoint d p) i = (m : ℚ) := by
  obtain ⟨a, ha⟩ := exists_eq_add_smul_of_intPhaseSpaceMod_eq d h
  intro i
  refine ⟨a i, ?_⟩
  rw [ha]
  simp only [Pi.sub_apply, shiftRationalPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdQ : (d : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
theorem not_isIntegralIndex_shiftRationalPoint (d : ℕ) (hd : 0 < d)
    {p : IntPhaseSpace} (hp : intPhaseSpaceMod d p ≠ 0) :
    ¬ IsIntegralIndex (shiftRationalPoint d p) := by
  rw [shiftRationalPoint_eq_cons]
  apply not_isIntegralIndex_div d hd
  intro hdvd
  exact hp ((intPhaseSpaceMod_eq_zero_iff_dvd d p).mpr hdvd)
theorem isIntegralIndex_shiftRationalPoint_of_mod_eq_zero (d : ℕ) [NeZero d]
    (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p = 0) :
    IsIntegralIndex (shiftRationalPoint d p) := by
  obtain ⟨h0, h1⟩ := (intPhaseSpaceMod_eq_zero_iff_dvd d p).mp hp
  have hdQ : (((d : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  exact isIntegralIndex_of_coords ⟨p 0 / (d : ℤ), by
    simpa only [shiftRationalPoint_eq_cons, Matrix.cons_val_zero, Int.cast_natCast] using
      (Int.cast_div h0 hdQ).symm⟩ ⟨p 1 / (d : ℤ), by
    simpa [shiftRationalPoint_eq_cons] using (Int.cast_div h1 hdQ).symm⟩
lemma exists_intCast_mul_shiftRationalPoint (d : ℕ) (q : IntPhaseSpace) (i : Fin 2) :
    ∃ n : ℤ, (d : ℚ) * shiftRationalPoint d q i = (n : ℚ) := by
  rcases eq_or_ne ((d : ℚ)) 0 with h | h
  · exact ⟨0, by simp [shiftRationalPoint, h]⟩
  · refine ⟨q i, ?_⟩
    simp only [shiftRationalPoint]
    field_simp
lemma exists_intCast_mul_shiftRationalPoint_sub (d : ℕ) (q p : IntPhaseSpace) (i : Fin 2) :
    ∃ n : ℤ, (d : ℚ) * (shiftRationalPoint d q - shiftRationalPoint d p) i = (n : ℚ) := by
  rcases eq_or_ne ((d : ℚ)) 0 with h | h
  · exact ⟨0, by simp [shiftRationalPoint, h]⟩
  · refine ⟨q i - p i, ?_⟩
    simp only [Pi.sub_apply, shiftRationalPoint]
    field_simp
    push_cast
    ring
lemma shiftZaunerAction_add (lam c : ℤ) (Lz : (Matrix (Fin 2) (Fin 2) ℤ))
    (q : IntPhaseSpace) :
    shiftZaunerAction (lam + c) Lz q = shiftZaunerAction lam Lz q + c • q := by
  unfold shiftZaunerAction
  rw [add_smul, add_right_comm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
lemma intSymplecticForm_add_smul (p x q : IntPhaseSpace) (c : ℤ) :
    intSymplecticForm p (x + c • q) = intSymplecticForm p x + c * intSymplecticForm p q := by
  simp only [intSymplecticForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma intSymplecticForm_add_smul_left (p a q : IntPhaseSpace) (c : ℤ) :
    intSymplecticForm (p + c • a) q = intSymplecticForm p q + c * intSymplecticForm a q := by
  simp only [intSymplecticForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
namespace AdmissibleTuple
lemma IsAssociatedStabilizerPair.A_mem_gammaSubgroup {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (hp : t.IsAssociatedStabilizerPair A_t Lz) {r : Fin 2 → ℚ}
    (hr : ∀ i, ∃ n : ℤ, (t.d : ℚ) * r i = (n : ℚ)) :
    A_t ∈ gammaSubgroup r :=
  mem_gammaSubgroup_of_mem_Gamma
    (BinaryQF.mem_stabilityGroupLevel_iff.mp hp.A_mem_stabilityGroupLevel).2 hr
lemma IsAssociatedStabilizerPair.sfModularCocycleReal'_A {t : AdmissibleTuple}
    {A_t Lz : SL(2, ℤ)} (hp : t.IsAssociatedStabilizerPair A_t Lz) (q : IntPhaseSpace) (τ : ℝ) :
    sfModularCocycleReal' (shiftRationalPoint t.d q) A_t τ =
      sfModularCocycleRealTotal (shiftRationalPoint t.d q) A_t
        (hp.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d q)) τ :=
  sfModularCocycleReal'_of_mem _ _
lemma IsAssociatedStabilizerPair.sfModularCocycleReal'_A_inv {t : AdmissibleTuple}
    {A_t Lz : SL(2, ℤ)} (hp : t.IsAssociatedStabilizerPair A_t Lz) (q p : IntPhaseSpace) (τ : ℝ) :
    sfModularCocycleReal' (shiftRationalPoint t.d q - shiftRationalPoint t.d p) A_t⁻¹ τ =
      sfModularCocycleRealTotal (shiftRationalPoint t.d q - shiftRationalPoint t.d p) A_t⁻¹
        (inv_mem_gammaSubgroup
          (hp.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint_sub t.d q p))) τ :=
  sfModularCocycleReal'_of_mem _ _
noncomputable def shiftConvolutionSum (t : AdmissibleTuple)
    (A_t Lz : SL(2, ℤ)) (lam : ℤ)
    (I : PhaseSpaceTransversal t.d) (p : IntPhaseSpace) : ℂ :=
  ∑ c : PhaseSpaceMod t.d,
    (standardRoot t.d) ^
        ((t.r : ℤ) * intSymplecticForm p
          (shiftZaunerAction lam (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr c))) *
      sfModularCocycleReal' (shiftRationalPoint t.d (I.repr c)) A_t t.Q.rootPlus *
      sfModularCocycleReal'
        (shiftRationalPoint t.d (I.repr c) - shiftRationalPoint t.d p) A_t⁻¹ t.Q.rootPlus
def IsShift (t : AdmissibleTuple) (A_t Lz : SL(2, ℤ))
    (lam : ℤ) : Prop :=
  t.IsShiftCoprime lam ∧
    ∀ (p : IntPhaseSpace) (I : PhaseSpaceTransversal t.d),
      I.repr 0 = 0 → I.repr (intPhaseSpaceMod t.d p) = p →
      t.shiftConvolutionSum A_t Lz lam I p =
        if intPhaseSpaceMod t.d p = 0 then (t.d : ℂ) ^ 2 else 0
theorem IsShift.isShiftCoprime {t : AdmissibleTuple} {A Lz : SL(2, ℤ)} {lam : ℤ}
    (h : t.IsShift A Lz lam) : t.IsShiftCoprime lam := h.1
theorem IsShift.convolution_eq {t : AdmissibleTuple} {A Lz : SL(2, ℤ)} {lam : ℤ}
    (h : t.IsShift A Lz lam) (p : IntPhaseSpace) (I : PhaseSpaceTransversal t.d)
    (hI0 : I.repr 0 = 0) (hIp : I.repr (intPhaseSpaceMod t.d p) = p) :
    t.shiftConvolutionSum A Lz lam I p =
      if intPhaseSpaceMod t.d p = 0 then (t.d : ℂ) ^ 2 else 0 := h.2 p I hI0 hIp
theorem IsShift.intro {t : AdmissibleTuple} {A Lz : SL(2, ℤ)} {lam : ℤ}
    (hc : t.IsShiftCoprime lam)
    (he : ∀ (p : IntPhaseSpace) (I : PhaseSpaceTransversal t.d),
      I.repr 0 = 0 → I.repr (intPhaseSpaceMod t.d p) = p →
        t.shiftConvolutionSum A Lz lam I p =
          if intPhaseSpaceMod t.d p = 0 then (t.d : ℂ) ^ 2 else 0) :
    t.IsShift A Lz lam := ⟨hc, he⟩
end AdmissibleTuple
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
namespace AdmissibleTuple
theorem IsAssociatedStabilizerPair.sfModularCocycleRealTotal_shiftRationalPoint_congr
    {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) (p p' : IntPhaseSpace)
    (hmod : intPhaseSpaceMod t.d p' = intPhaseSpaceMod t.d p)
    (hp : intPhaseSpaceMod t.d p ≠ 0) :
    sfModularCocycleRealTotal (shiftRationalPoint t.d p') A_t
        (h.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p')) t.Q.rootPlus =
      sfModularCocycleRealTotal (shiftRationalPoint t.d p) A_t
        (h.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p)) t.Q.rootPlus := by
  have hd : 0 < t.d := by
    rw [t.d_eq_dimension]
    exact t.triple.dimension_pos
  exact sfModularCocycleRealTotal_congr_of_sub_intVec
    (shiftRationalPoint t.d p) (shiftRationalPoint t.d p') A_t
    (h.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p))
    (h.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p'))
    t.form_admissible.rootPlus_irrational
    (not_isIntegralIndex_shiftRationalPoint t.d hd hp)
    h.ofReal_rootPlus_mem_sfDomain h.ofReal_rootPlus_mem_sfDomain_inv
    h.flt_A_rootPlus h.lowerLeft_A_ne_zero
    (exists_intCast_shiftRationalPoint_sub_of_mod_eq t.d hd hmod)
noncomputable def candidateNormGhostOverlap (t : AdmissibleTuple) (A : SL(2, ℤ))
    (p : IntPhaseSpace) : ℂ :=
  t.sfPhase A p * sfModularCocycleReal' (shiftRationalPoint t.d p) A t.Q.rootPlus
lemma candidateNormGhostOverlap_eq_sfPhase_mul {t : AdmissibleTuple}
    {A_t Lz : SL(2, ℤ)} (hp : t.IsAssociatedStabilizerPair A_t Lz) (p : IntPhaseSpace) :
    t.candidateNormGhostOverlap A_t p =
      t.sfPhase A_t p *
        sfModularCocycleRealTotal (shiftRationalPoint t.d p) A_t
          (hp.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p)) t.Q.rootPlus := by
  rw [candidateNormGhostOverlap, hp.sfModularCocycleReal'_A]
theorem IsAssociatedStabilizerPair.candidateNormGhostOverlap_quasiperiodic
    {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) :
    IsGhostOverlapQuasiperiodic t.d (t.candidateNormGhostOverlap A_t) := by
  intro p p' hmod hp
  rw [candidateNormGhostOverlap_eq_sfPhase_mul h p',
    candidateNormGhostOverlap_eq_sfPhase_mul h p,
    t.sfPhase_transport A_t p p' hmod,
    h.sfModularCocycleRealTotal_shiftRationalPoint_congr p p' hmod hp]
  ring
theorem IsAssociatedStabilizerPair.candidateNormGhostOverlap_dbar_periodic
    {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) {p p' : IntPhaseSpace}
    (hmod : intPhaseSpaceMod (dbar t.d) p' = intPhaseSpaceMod (dbar t.d) p)
    (hp : intPhaseSpaceMod t.d p ≠ 0) :
    t.candidateNormGhostOverlap A_t p' = t.candidateNormGhostOverlap A_t p :=
  h.candidateNormGhostOverlap_quasiperiodic.eq_of_dbar_eq hmod hp
end AdmissibleTuple
end SIC
end
end

section
noncomputable section
namespace SIC
noncomputable def principalNormGhostOverlap (d : ℕ) [NeZero d] (p : IntPhaseSpace) : ℂ :=
  (if intPhaseSpaceMod d p = 0 then -1 else 1) *
    (displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
      (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
        (canonicalIntPhaseSpaceRep d p 1) : ℂ))
lemma principalNormGhostOverlap_of_mod_ne_zero (d : ℕ) [NeZero d] {p : IntPhaseSpace}
    (hp : intPhaseSpaceMod d p ≠ 0) :
    principalNormGhostOverlap d p =
      displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
        (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
          (canonicalIntPhaseSpaceRep d p 1) : ℂ) := by
  rw [principalNormGhostOverlap, ite_eq_right hp, one_mul]
lemma principalNormGhostOverlap_of_mod_eq_zero (d : ℕ) [NeZero d] {p : IntPhaseSpace}
    (hp : intPhaseSpaceMod d p = 0) :
    principalNormGhostOverlap d p =
      -(displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
        (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
          (canonicalIntPhaseSpaceRep d p 1) : ℂ)) := by
  rw [principalNormGhostOverlap, ite_eq_left hp]
  ring
lemma principalNormGhostOverlap_ne_zero (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    principalNormGhostOverlap d p ≠ 0 := by
  rw [principalNormGhostOverlap]
  refine mul_ne_zero (by split_ifs <;> norm_num)
    (mul_ne_zero (zpow_ne_zero _ (displacementPhase_ne_zero d)) ?_)
  exact Complex.ofReal_ne_zero.mpr (principalTripleDoubleSine_ne_zero d _ _)
lemma principalNormGhostOverlap_canonRep (d : ℕ) [NeZero d] (p : IntPhaseSpace)
    (hp : intPhaseSpaceMod d p ≠ 0) :
    principalNormGhostOverlap d (canonicalIntPhaseSpaceRep d p) =
      (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
        (canonicalIntPhaseSpaceRep d p 1) : ℂ) := by
  have hidem := canonicalIntPhaseSpaceRep_idem d p
  have hmod := intPhaseSpaceMod_canonicalIntPhaseSpaceRep d p
  rw [principalNormGhostOverlap_of_mod_ne_zero d (hmod ▸ hp), hidem, intSymplecticForm]
  ring_nf
  simp
private lemma symplectic_canonRep_eq_d_mul (d : ℕ) (p : IntPhaseSpace) :
    ∃ k : ℤ, intSymplecticForm p (canonicalIntPhaseSpaceRep d p) = (d : ℤ) * k := by
  have hdvd : ∀ i, ∃ k : ℤ, p i = canonicalIntPhaseSpaceRep d p i + (d : ℤ) * k := by
    intro i
    have h : Int.ModEq (d : ℤ) (canonicalIntPhaseSpaceRep d p i) (p i) :=
      canonicalIntPhaseSpaceRep_emod d p i
    obtain ⟨k, hk⟩ := Int.ModEq.dvd h
    exact ⟨k, by linarith⟩
  obtain ⟨m0, hm0⟩ := hdvd 0
  obtain ⟨m1, hm1⟩ := hdvd 1
  refine ⟨m1 * canonicalIntPhaseSpaceRep d p 0 - m0 * canonicalIntPhaseSpaceRep d p 1, ?_⟩
  simp only [intSymplecticForm, hm0, hm1]
  ring
theorem principalNormGhostOverlap_isReal (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    ∃ x : ℝ, principalNormGhostOverlap d p = (x : ℂ) := by
  obtain ⟨k, hk⟩ := symplectic_canonRep_eq_d_mul d p
  set y : ℝ := (-1 : ℝ) ^ ((((d : ℕ) + 1 : ℕ) : ℤ) * k) *
    principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
      (canonicalIntPhaseSpaceRep d p 1) with hy
  have hval : displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
      (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
        (canonicalIntPhaseSpaceRep d p 1) : ℂ) = (y : ℂ) := by
    rw [hk, displacementPhase_zpow_d_mul, hy]
    push_cast
    ring
  by_cases hp : intPhaseSpaceMod d p = 0
  · refine ⟨-y, ?_⟩
    rw [principalNormGhostOverlap_of_mod_eq_zero d hp, hval]
    push_cast
    ring
  · exact ⟨y, by rw [principalNormGhostOverlap_of_mod_ne_zero d hp, hval]⟩
theorem principalNormGhostOverlap_transport (d : ℕ) [NeZero d] (p p' : IntPhaseSpace)
    (hmod : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    principalNormGhostOverlap d p' =
      displacementPhase d ^ intSymplecticForm p' p * principalNormGhostOverlap d p := by
  have hcan := canonicalIntPhaseSpaceRep_eq_of_mod_eq d hmod
  have hshift : ∀ i, ∃ k : ℤ, p' i = p i + (d : ℤ) * k := by
    intro i
    obtain ⟨k, hk⟩ := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun hmod i)).dvd
    exact ⟨-k, by linarith⟩
  have hcshift : ∀ i, ∃ k : ℤ, canonicalIntPhaseSpaceRep d p i = p i + (d : ℤ) * k := by
    intro i
    have h : Int.ModEq (d : ℤ) (canonicalIntPhaseSpaceRep d p i) (p i) :=
      canonicalIntPhaseSpaceRep_emod d p i
    obtain ⟨k, hk⟩ := Int.ModEq.dvd h
    exact ⟨-k, by linarith⟩
  obtain ⟨q0, hq0⟩ := hshift 0
  obtain ⟨q1, hq1⟩ := hshift 1
  obtain ⟨m0, hm0⟩ := hcshift 0
  obtain ⟨m1, hm1⟩ := hcshift 1
  have hexp : intSymplecticForm p' (canonicalIntPhaseSpaceRep d p) =
      intSymplecticForm p' p + intSymplecticForm p (canonicalIntPhaseSpaceRep d p) +
        (d : ℤ) * ((d : ℤ) * (q1 * m0 - q0 * m1)) := by
    simp only [intSymplecticForm, hq0, hq1, hm0, hm1]
    ring
  rw [principalNormGhostOverlap, principalNormGhostOverlap, hmod, hcan, hexp,
    zpow_add₀ (displacementPhase_ne_zero d), zpow_add₀ (displacementPhase_ne_zero d),
    displacementPhase_zpow_d_sq_mul]
  ring
theorem principalNormGhostOverlap_quasiperiodic (d : ℕ) [NeZero d] :
    IsGhostOverlapQuasiperiodic d (principalNormGhostOverlap d) :=
  fun p p' hmod _ ↦ principalNormGhostOverlap_transport d p p' hmod
theorem principalNormGhostOverlap_dbar_periodic (d : ℕ) [NeZero d] (p p' : IntPhaseSpace)
    (hmod : intPhaseSpaceMod (dbar d) p' = intPhaseSpaceMod (dbar d) p) :
    principalNormGhostOverlap d p' = principalNormGhostOverlap d p := by
  have hmodEq : ∀ i, Int.ModEq (dbar d : ℤ) (p' i) (p i) := fun i ↦
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun hmod i)
  have hd : ∀ i, Int.ModEq (d : ℤ) (p' i) (p i) := fun i ↦
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_dbar d)) (hmodEq i)
  have hmodd : intPhaseSpaceMod d p' = intPhaseSpaceMod d p := by
    funext i
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hd i)
  have hshift : ∀ i, ∃ k : ℤ, p' i = p i + (dbar d : ℤ) * k := by
    intro i
    obtain ⟨k, hk⟩ := (hmodEq i).dvd
    exact ⟨-k, by linarith⟩
  obtain ⟨q0, hq0⟩ := hshift 0
  obtain ⟨q1, hq1⟩ := hshift 1
  have hexp : intSymplecticForm p' p = (dbar d : ℤ) * (q1 * p 0 - q0 * p 1) := by
    simp only [intSymplecticForm, hq0, hq1]
    ring
  have hxi : displacementPhase d ^ ((dbar d : ℤ) * (q1 * p 0 - q0 * p 1)) = 1 :=
    displacementPhase_zpow_eq_one_of_dbar_dvd (dvd_mul_right _ _)
  rw [principalNormGhostOverlap_transport d p p' hmodd, hexp, hxi, one_mul]
noncomputable def principalNormGhostOverlapReal (d : ℕ) [NeZero d] (p : IntPhaseSpace) : ℝ :=
  (principalNormGhostOverlap d p).re
@[simp]
lemma ofReal_principalNormGhostOverlapReal (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    ((principalNormGhostOverlapReal d p : ℝ) : ℂ) = principalNormGhostOverlap d p := by
  obtain ⟨x, hx⟩ := principalNormGhostOverlap_isReal d p
  rw [principalNormGhostOverlapReal, hx]
  simp
theorem principalNormGhostOverlapReal_dbar_periodic (d : ℕ) [NeZero d] (p p' : IntPhaseSpace)
    (hmod : intPhaseSpaceMod (dbar d) p' = intPhaseSpaceMod (dbar d) p) :
    principalNormGhostOverlapReal d p' = principalNormGhostOverlapReal d p := by
  rw [principalNormGhostOverlapReal, principalNormGhostOverlapReal,
    principalNormGhostOverlap_dbar_periodic d p p' hmod]
private lemma eq_zero_of_canon_intCast_eq_zero {d : ℕ} {c : ℤ} (hc : 0 ≤ c) (hc' : c < (d : ℤ))
    (h : ((c : ZMod d) = 0)) : c = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    (by rw [abs_of_nonneg hc]; exact hc')
theorem principalNormGhostOverlap_reciprocal_canon (d : RankOneDimension) (c0 c1 : ℤ)
    (hc0 : 0 ≤ c0) (hc0' : c0 < (d : ℤ)) (hc1 : 0 ≤ c1) (hc1' : c1 < (d : ℤ))
    (hne : ¬ (c0 = 0 ∧ c1 = 0)) :
    principalNormGhostOverlap d ![c0, c1] * principalNormGhostOverlap d ![-c0, -c1] = 1 := by
  have htriple := principalTripleDoubleSine_mul_negRes d d.property c0 c1 hc0 hc0' hc1 hc1' hne
  have htripleC : (principalTripleDoubleSine d c0 c1 : ℂ) *
      (principalTripleDoubleSine d (negRes d c0) (negRes d c1) : ℂ) =
      (-1 : ℂ) ^ (principalSignExp d c0 c1 +
        principalSignExp d (negRes d c0) (negRes d c1)) := by
    have := congrArg (Complex.ofReal) htriple
    push_cast at this
    exact this
  have hcan0 : canonicalIntPhaseSpaceRep d ![c0, c1] = ![c0, c1] := by
    funext i
    fin_cases i <;> simp [canonicalIntPhaseSpaceRep, Int.emod_eq_of_lt, hc0, hc0', hc1, hc1']
  have hcan1 : canonicalIntPhaseSpaceRep d ![-c0, -c1] = ![negRes d c0, negRes d c1] := by
    funext i
    fin_cases i <;> simp [canonicalIntPhaseSpaceRep, negRes]
  have hmodne : intPhaseSpaceMod d (![c0, c1] : IntPhaseSpace) ≠ 0 := by
    intro h
    exact hne ⟨eq_zero_of_canon_intCast_eq_zero hc0 hc0'
        (by simpa [intPhaseSpaceMod] using congrFun h 0),
      eq_zero_of_canon_intCast_eq_zero hc1 hc1'
        (by simpa [intPhaseSpaceMod] using congrFun h 1)⟩
  have hmodne' : intPhaseSpaceMod d (![-c0, -c1] : IntPhaseSpace) ≠ 0 := by
    intro h
    refine hmodne ?_
    funext i
    have hi := congrFun h i
    fin_cases i <;> simpa [intPhaseSpaceMod, neg_eq_zero] using hi
  rw [principalNormGhostOverlap_of_mod_ne_zero d hmodne,
    principalNormGhostOverlap_of_mod_ne_zero d hmodne', hcan0, hcan1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hself : intSymplecticForm (![c0, c1] : IntPhaseSpace) (![c0, c1] : IntPhaseSpace) = 0 := by
    simp [intSymplecticForm]; ring
  rw [hself, zpow_zero, one_mul]
  rcases eq_or_ne c0 0 with hc0z | hc0nz
  · have hc1nz : c1 ≠ 0 := fun h ↦ hne ⟨hc0z, h⟩
    have hc1pos : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm hc1nz)
    have hσ' : intSymplecticForm (![-c0, -c1] : IntPhaseSpace)
        (![negRes d c0, negRes d c1] : IntPhaseSpace) = 0 := by
      simp [intSymplecticForm, hc0z, negRes_zero]
    rw [hσ', zpow_zero, one_mul, htripleC]
    refine Even.neg_one_zpow ?_
    rw [hc0z, negRes_zero, negRes_eq_sub c1 hc1pos hc1']
    exact reciprocal_sign_even_zero_fst d c1 hc1pos hc1'
  · rcases eq_or_ne c1 0 with hc1z | hc1nz
    · have hc0pos : 0 < c0 := lt_of_le_of_ne hc0 (Ne.symm hc0nz)
      have hσ' : intSymplecticForm (![-c0, -c1] : IntPhaseSpace)
          (![negRes d c0, negRes d c1] : IntPhaseSpace) = 0 := by
        simp [intSymplecticForm, hc1z, negRes_zero]
      rw [hσ', zpow_zero, one_mul, htripleC]
      refine Even.neg_one_zpow ?_
      rw [hc1z, negRes_zero, principalSignExp_comm d c0 0, principalSignExp_comm d (negRes d c0) 0,
        negRes_eq_sub c0 hc0pos hc0']
      exact reciprocal_sign_even_zero_fst d c0 hc0pos hc0'
    · have hc0pos : 0 < c0 := lt_of_le_of_ne hc0 (Ne.symm hc0nz)
      have hc1pos : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm hc1nz)
      have hnc0 : negRes d c0 = (d : ℤ) - c0 := negRes_eq_sub c0 hc0pos hc0'
      have hnc1 : negRes d c1 = (d : ℤ) - c1 := negRes_eq_sub c1 hc1pos hc1'
      have hσ' : intSymplecticForm (![-c0, -c1] : IntPhaseSpace)
          (![negRes d c0, negRes d c1] : IntPhaseSpace) = (d : ℤ) * (c0 - c1) := by
        simp only [intSymplecticForm, Matrix.cons_val_zero, Matrix.cons_val_one, hnc0, hnc1]
        ring
      rw [hσ', displacementPhase_zpow_d_mul,
        show (principalTripleDoubleSine d c0 c1 : ℂ) *
            ((-1 : ℂ) ^ (((d + 1 : ℕ) : ℤ) * (c0 - c1)) *
              (principalTripleDoubleSine d (negRes d c0) (negRes d c1) : ℂ)) =
            ((principalTripleDoubleSine d c0 c1 : ℂ) *
              (principalTripleDoubleSine d (negRes d c0) (negRes d c1) : ℂ)) *
            (-1 : ℂ) ^ (((d + 1 : ℕ) : ℤ) * (c0 - c1)) from by ring,
        htripleC, ← zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)]
      refine Even.neg_one_zpow ?_
      rw [hnc0, hnc1, add_comm]
      exact_mod_cast reciprocal_sign_even_generic d c0 c1
theorem principalNormGhostOverlap_reciprocal (d : RankOneDimension) (p : IntPhaseSpace)
    (hp : intPhaseSpaceMod d p ≠ 0) :
    principalNormGhostOverlap d p * principalNormGhostOverlap d (-p) = 1 := by
  set c0 := canonicalIntPhaseSpaceRep d p 0 with hc0def
  set c1 := canonicalIntPhaseSpaceRep d p 1 with hc1def
  have hc0 : 0 ≤ c0 := canonicalIntPhaseSpaceRep_nonneg (by omega) p 0
  have hc0' : c0 < (d : ℤ) := canonicalIntPhaseSpaceRep_lt (by omega) p 0
  have hc1 : 0 ≤ c1 := canonicalIntPhaseSpaceRep_nonneg (by omega) p 1
  have hc1' : c1 < (d : ℤ) := canonicalIntPhaseSpaceRep_lt (by omega) p 1
  have hne : ¬ (c0 = 0 ∧ c1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hp
    funext i
    fin_cases i
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero h0)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero h1)
  have hceq : canonicalIntPhaseSpaceRep d p = ![c0, c1] := by
    funext i; fin_cases i <;> rfl
  have hmod_pc := intPhaseSpaceMod_canonicalIntPhaseSpaceRep d p
  have hmod_nc : intPhaseSpaceMod d (-(canonicalIntPhaseSpaceRep d p)) =
      intPhaseSpaceMod d (-p) := by
    funext i
    simp only [intPhaseSpaceMod, Pi.neg_apply, Int.cast_neg]
    exact congrArg Neg.neg (congrFun hmod_pc i)
  have hstep1 :=
    principalNormGhostOverlap_transport d (canonicalIntPhaseSpaceRep d p) p hmod_pc.symm
  have hstep2 := principalNormGhostOverlap_transport d (-(canonicalIntPhaseSpaceRep d p)) (-p)
    hmod_nc.symm
  have hrecip := principalNormGhostOverlap_reciprocal_canon d c0 c1 hc0 hc0' hc1 hc1' hne
  have hnegeq : -(![c0, c1] : IntPhaseSpace) = (![-c0, -c1] : IntPhaseSpace) := by
    funext i; fin_cases i <;> simp
  rw [hstep1, hstep2, hceq, hnegeq, mul_mul_mul_comm, hrecip, mul_one]
  have hexp : intSymplecticForm p (![c0, c1] : IntPhaseSpace) +
      intSymplecticForm (-p) (![-c0, -c1] : IntPhaseSpace)
      = 2 * intSymplecticForm p (![c0, c1] : IntPhaseSpace) := by
    simp only [intSymplecticForm, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply]
    ring
  rw [← zpow_add₀ (displacementPhase_ne_zero d), hexp]
  obtain ⟨k, hk⟩ := symplectic_canonRep_eq_d_mul d p
  rw [hceq] at hk
  rw [hk]
  have h2dk : (2 : ℤ) * ((d : ℤ) * k) = (((2 * d : ℕ) : ℤ)) * k := by push_cast; ring
  rw [h2dk, zpow_mul, zpow_natCast, displacementPhase_pow_two_d, one_zpow]
noncomputable def principalNormGhostOverlapQuotient (d : ℕ) [NeZero d]
    (q : PhaseSpaceMod (dbar d)) : ℝ :=
  principalNormGhostOverlapReal d (fun i => ((q i).val : ℤ))
lemma principalNormGhostOverlapQuotient_eq (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    principalNormGhostOverlapQuotient d (intPhaseSpaceMod (dbar d) p) =
      principalNormGhostOverlapReal d p := by
  unfold principalNormGhostOverlapQuotient
  have hd0 : d ≠ 0 := NeZero.ne d
  apply principalNormGhostOverlapReal_dbar_periodic
  funext i
  simp [intPhaseSpaceMod]
noncomputable def principalGhostOverlapData (d : RankOneDimension) : GhostOverlapData d :=
  { normalized := principalNormGhostOverlapQuotient d
    reciprocal := fun p hp => by
      rw [principalNormGhostOverlapQuotient_eq, principalNormGhostOverlapQuotient_eq]
      have hcomplex := principalNormGhostOverlap_reciprocal d p hp
      have h1 := ofReal_principalNormGhostOverlapReal d p
      have h2 := ofReal_principalNormGhostOverlapReal d (-p)
      have hcast : ((principalNormGhostOverlapReal d p *
          principalNormGhostOverlapReal d (-p) : ℝ) : ℂ) = (1 : ℂ) := by
        rw [Complex.ofReal_mul, h1, h2, hcomplex]
      exact_mod_cast hcast }
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
noncomputable def principalGhostFiducialData (d : RankOneDimension) : GhostFiducialData d :=
  { overlaps := principalGhostOverlapData d
    twist := 1 }
lemma principalGhostFiducialData_integerPullback (d : RankOneDimension) :
    (principalGhostFiducialData d).overlaps.integerPullback =
      principalNormGhostOverlap d := by
  funext p
  simp only [GhostOverlapData.integerPullback, principalGhostFiducialData,
    principalGhostOverlapData]
  rw [principalNormGhostOverlapQuotient_eq, ofReal_principalNormGhostOverlapReal]
theorem hasRepresentativeIndependentSummand_principal (d : RankOneDimension) :
    (principalGhostFiducialData d).HasRepresentativeIndependentSummand := by
  apply GhostFiducialData.hasRepresentativeIndependentSummand_of_quasiperiodic
  rw [principalGhostFiducialData_integerPullback]
  exact principalNormGhostOverlap_quasiperiodic d
noncomputable def principalGhostCandidate (d : RankOneDimension) : (Matrix (Fin d) (Fin d) ℂ) :=
  ghostFiducialMatrix 1 (principalGhostFiducialData d) (canonicalPhaseSpaceTransversal d)
theorem principalGhostCandidate_isGhostFiducialWith (d : RankOneDimension)
    (hidem : principalGhostCandidate d ^ 2 = principalGhostCandidate d) :
    IsGhostFiducialWith 1 (principalGhostCandidate d)
      (principalGhostFiducialData d) := by
  exact isGhostFiducialWith_of_idempotent _ _
    (hasRepresentativeIndependentSummand_principal d) rfl hidem
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def LiveConversionCondition {d : ℕ} (s : GhostFiducialData d)
    (g : ComplexGaloisAutomorphism) : Prop :=
  ∀ p : IntPhaseSpace, intPhaseSpaceMod d p ≠ 0 →
    ‖g (s.normalizedCoefficient p)‖ = 1
def liveNormalizedCoefficient (d : ℕ) [NeZero d] (s : GhostFiducialData d)
    (g : ComplexGaloisAutomorphism) (p : IntPhaseSpace) : ℂ :=
  g (s.normalizedCoefficient (Matrix.mulVec (galoisInverseIndexMatrix d g) p))
theorem liveNormalizedCoefficient_mulVec (d : ℕ) [NeZero d] (s : GhostFiducialData d)
    (g : ComplexGaloisAutomorphism) (p : IntPhaseSpace) :
    liveNormalizedCoefficient d s g
        (Matrix.mulVec (galoisIndexMatrix (galoisExponent d g)) p) =
      g (s.normalizedCoefficient p) := by
  rw [liveNormalizedCoefficient]
  exact congrArg g (s.normalizedCoefficient_dbar_periodic
    (galoisInverseIndexMatrix_mulVec_mulVec d g p))
theorem IsGhostOverlapQuasiperiodic.liveNormalizedCoefficient_quasiperiodic
    {d : ℕ} [NeZero d]
    (s : GhostFiducialData d)
    (hs : IsGhostOverlapQuasiperiodic d s.normalizedCoefficient)
    (g : ComplexGaloisAutomorphism) :
    IsGhostOverlapQuasiperiodic d (liveNormalizedCoefficient d s g) := by
  intro p p' hmod hp
  set H' := galoisInverseIndexMatrix d g with hH'
  have hmod' : intPhaseSpaceMod d (Matrix.mulVec H' p') =
      intPhaseSpaceMod d (Matrix.mulVec H' p) :=
    intPhaseSpaceMod_matrix_mulVec_eq H' hmod
  have hp' : intPhaseSpaceMod d (Matrix.mulVec H' p) ≠ 0 :=
    intPhaseSpaceMod_matrix_mulVec_ne_zero H'
      (galoisInverseIndexMatrix_det_isCoprime d g) hp
  have hqp := hs _ _ hmod' hp'
  rw [intSymplecticForm_matrix_mulVec] at hqp
  rw [liveNormalizedCoefficient, liveNormalizedCoefficient, hqp, map_mul,
    map_displacementPhase_zpow]
  congr 1
  refine displacementPhase_zpow_eq_of_dbar_dvd_sub ?_
  have hdvd : (dbar d : ℤ) ∣ ((galoisExponent d g : ℤ) * H'.det - 1) := by
    have h := galoisExponent_mul_galoisExponentInv d g
    rw [hH', galoisInverseIndexMatrix, galoisIndexMatrix_det]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (dbar d)).mp ?_
    push_cast
    rw [sub_eq_zero, h]
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t * intSymplecticForm p' p, ?_⟩
  have : (galoisExponent d g : ℤ) * (H'.det * intSymplecticForm p' p) -
      intSymplecticForm p' p =
      ((galoisExponent d g : ℤ) * H'.det - 1) * intSymplecticForm p' p := by
    ring
  rw [this, ht]
  ring
theorem IsGhostOverlapQuasiperiodic.liveSummand_respectsResidues {d : ℕ} [NeZero d]
    (s : GhostFiducialData d)
    (hs : IsGhostOverlapQuasiperiodic d s.normalizedCoefficient)
    (g : ComplexGaloisAutomorphism) :
    RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => liveNormalizedCoefficient d s g p • integerDisplacement d p) := by
  have hqp := hs.liveNormalizedCoefficient_quasiperiodic s g
  have h := hqp.rawTwistedNormalizedGhostSummand_respectsResidues
    (1 : (Matrix (Fin 2) (Fin 2) ℤ)) (by simpa using isCoprime_one_left)
  intro p p' hmod hp
  have := h p p' hmod hp
  simpa only [rawTwistedNormalizedGhostSummand, Matrix.one_mulVec] using this
theorem IsGhostFiducialWith.mapMatrix_eq_mulVec_sum {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s) (g : ComplexGaloisAutomorphism)
    (I : PhaseSpaceTransversal d) :
    g.mapMatrix P =
      ((r : ℂ) / (d : ℂ)) • 1 +
        g (ghostFiducialPrefactor d r : ℂ) •
          ∑ q : PhaseSpaceMod d, if q = 0 then 0 else
            g (s.normalizedCoefficient (I.repr q)) •
              integerDisplacement d
                (Matrix.mulVec (galoisIndexMatrix (galoisExponent d g)) (I.repr q)) := by
  have h1 : g ((r : ℂ) / (d : ℂ)) •
      g.mapMatrix (1 : (Matrix (Fin d) (Fin d) ℂ)) =
      ((r : ℂ) / (d : ℂ)) • (1 : (Matrix (Fin d) (Fin d) ℂ)) := by
    simp
  have h2 : ∀ q : PhaseSpaceMod d,
      g.mapMatrix (if q = 0 then 0 else
        s.overlaps.normalized (s.twistedIndex (I.repr q)) •
          integerDisplacement d (I.repr q)) =
        if q = 0 then 0 else
          g (s.normalizedCoefficient (I.repr q)) •
            integerDisplacement d
              (Matrix.mulVec (galoisIndexMatrix (galoisExponent d g)) (I.repr q)) := by
    intro q
    by_cases hq : q = 0
    · simp [hq]
    · rw [ite_eq_right hq, ite_eq_right hq, RCLike.real_smul_eq_coe_smul (K := ℂ), mapMatrix_smul,
        mapMatrix_integerDisplacement]
      rfl
  rw [hP.expansion I, ghostFiducialMatrix, map_add,
    RCLike.real_smul_eq_coe_smul (K := ℂ), mapMatrix_smul, mapMatrix_smul, map_sum, h1,
    Finset.sum_congr rfl (fun q _ => h2 q)]
  rfl
set_option maxHeartbeats 5000000 in
theorem IsGhostFiducialWith.mapMatrix_eq_live_sum {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s)
    (hs : IsGhostOverlapQuasiperiodic d s.normalizedCoefficient)
    (g : ComplexGaloisAutomorphism) (I : PhaseSpaceTransversal d) :
    g.mapMatrix P =
      ((r : ℂ) / (d : ℂ)) • 1 +
        g (ghostFiducialPrefactor d r : ℂ) •
          ∑ q : PhaseSpaceMod d, if q = 0 then 0 else
            liveNormalizedCoefficient d s g (I.repr q) •
              integerDisplacement d (I.repr q) := by
  rw [hP.mapMatrix_eq_mulVec_sum g I]
  congr 2
  refine Eq.trans ?_
    (sum_transversal_mulVec_eq_of_respectsResidues
      (fun p => liveNormalizedCoefficient d s g p • integerDisplacement d p)
      (hs.liveSummand_respectsResidues s g)
      (galoisIndexMatrix (galoisExponent d g)) (galoisIndexMatrix_det_isCoprime d g) I)
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q = 0
  · simp [hq]
  · rw [ite_eq_right hq, ite_eq_right hq, liveNormalizedCoefficient_mulVec]
theorem map_normalizedCoefficient_mul_neg {d : ℕ} [NeZero d]
    (s : GhostFiducialData d) (g : ComplexGaloisAutomorphism)
    (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p ≠ 0) :
    g (s.normalizedCoefficient p) * g (s.normalizedCoefficient (-p)) = 1 := by
  rw [← map_mul, s.normalizedCoefficient_mul_neg p hp, map_one]
theorem map_normalizedCoefficient_neg_eq_conj {d : ℕ} [NeZero d]
    (s : GhostFiducialData d) (g : ComplexGaloisAutomorphism)
    (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p ≠ 0)
    (hg : ‖g (s.normalizedCoefficient p)‖ = 1) :
    g (s.normalizedCoefficient (-p)) = starRingEnd ℂ (g (s.normalizedCoefficient p)) := by
  have hmul := map_normalizedCoefficient_mul_neg s g p hp
  rw [eq_inv_of_mul_eq_one_right hmul, Complex.inv_eq_conj hg]
theorem LiveConversionCondition.norm_liveNormalizedCoefficient {d : ℕ} [NeZero d]
    {s : GhostFiducialData d} {g : ComplexGaloisAutomorphism}
    (hg : LiveConversionCondition s g) (p : IntPhaseSpace)
    (hp : intPhaseSpaceMod d p ≠ 0) :
    ‖liveNormalizedCoefficient d s g p‖ = 1 :=
  hg _ (intPhaseSpaceMod_matrix_mulVec_ne_zero _
    (galoisInverseIndexMatrix_det_isCoprime d g) hp)
theorem LiveConversionCondition.liveNormalizedCoefficient_neg {d : ℕ} [NeZero d]
    {s : GhostFiducialData d} {g : ComplexGaloisAutomorphism}
    (hg : LiveConversionCondition s g) (p : IntPhaseSpace)
    (hp : intPhaseSpaceMod d p ≠ 0) :
    liveNormalizedCoefficient d s g (-p) =
      starRingEnd ℂ (liveNormalizedCoefficient d s g p) := by
  have hp' : intPhaseSpaceMod d
      (Matrix.mulVec (galoisInverseIndexMatrix d g) p) ≠ 0 :=
    intPhaseSpaceMod_matrix_mulVec_ne_zero _
      (galoisInverseIndexMatrix_det_isCoprime d g) hp
  rw [liveNormalizedCoefficient, liveNormalizedCoefficient, Matrix.mulVec_neg]
  exact map_normalizedCoefficient_neg_eq_conj s g _ hp' (hg _ hp')
set_option maxHeartbeats 5000000 in
theorem ghostFiducialPrefactor_sq_eq_ratCast (d r : ℕ) (hr : 0 < r) (hrd : r < d) :
    ((ghostFiducialPrefactor d r : ℝ) : ℂ) ^ 2 =
      (((((r : ℚ) * ((d : ℚ) - (r : ℚ))) /
        ((d : ℚ) ^ 2 * ((d : ℚ) ^ 2 - 1))) : ℚ) : ℂ) := by
  rw [ghostFiducialPrefactor, ← Complex.ofReal_pow,
    Real.sq_sqrt (Real.sqrt_pos.mp (ghostFiducialPrefactor_pos hr hrd)).le]
  push_cast
  ring
theorem isSelfAdjoint_map_ghostFiducialPrefactor (d r : ℕ) (hr : 0 < r) (hrd : r < d)
    (g : ComplexGaloisAutomorphism) :
    IsSelfAdjoint (g (ghostFiducialPrefactor d r : ℂ)) := by
  have hreal : IsSelfAdjoint (ghostFiducialPrefactor d r : ℂ) :=
    isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)
  rcases map_eq_self_or_neg_of_sq_eq_ratCast g
      (ghostFiducialPrefactor_sq_eq_ratCast d r hr hrd) with h | h <;> rw [h]
  · exact hreal
  · exact hreal.neg
theorem norm_map_ghostFiducialPrefactor_mul_dimension (d r : ℕ)
    (hr : 0 < r) (hrd : r < d) (g : ComplexGaloisAutomorphism) :
    ‖g (ghostFiducialPrefactor d r : ℂ)‖ * (d : ℝ) =
      Real.sqrt ((r * (d - r) : ℝ) / (d ^ 2 - 1)) := by
  rw [norm_map_eq_of_sq_eq_ratCast g
      (ghostFiducialPrefactor_sq_eq_ratCast d r hr hrd),
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (ghostFiducialPrefactor_pos hr hrd).le, ghostFiducialPrefactor_eq_div]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans hr hrd)))
theorem IsGhostFiducialWith.mapMatrix_isHermitian {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s)
    (g : ComplexGaloisAutomorphism) (hg : LiveConversionCondition s g)
    (hr : 0 < r) (hrd : r < d) :
    (g.mapMatrix P).IsHermitian := by
  have hs := hP.normalizedCoefficient_quasiperiodic hr hrd
  let I := canonicalPhaseSpaceTransversal d
  have hS : (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
      liveNormalizedCoefficient d s g (I.repr q) •
        integerDisplacement d (I.repr q)).IsHermitian :=
    isHermitian_transversal_sum_of_conj_symm _
      (hs.liveSummand_respectsResidues s g)
      (fun p hp => hg.liveNormalizedCoefficient_neg p hp) I
  have hA : (((r : ℂ) / (d : ℂ)) •
      (1 : (Matrix (Fin d) (Fin d) ℂ))).IsHermitian :=
    Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (by norm_num))
  have hB := hS.smul (isSelfAdjoint_map_ghostFiducialPrefactor d r hr hrd g)
  rw [hP.mapMatrix_eq_live_sum hs g I]
  exact hA.add hB
theorem IsGhostFiducialWith.mapMatrix_sq_eq_self {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s) (g : ComplexGaloisAutomorphism) :
    g.mapMatrix P ^ 2 = g.mapMatrix P :=
  SIC.mapMatrix_sq_eq_self g hP.idempotent
theorem IsGhostFiducialWith.trace_mapMatrix {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s) (g : ComplexGaloisAutomorphism) :
    (g.mapMatrix P).trace = (r : ℂ) := by
  rw [SIC.trace_mapMatrix, hP.expansion (canonicalPhaseSpaceTransversal d),
    trace_ghostFiducialMatrix]
  simp
theorem IsGhostFiducialWith.rank_mapMatrix {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s) (g : ComplexGaloisAutomorphism) :
    (g.mapMatrix P).rank = r :=
  rank_eq_of_idempotent_of_trace _ (hP.mapMatrix_sq_eq_self g) (hP.trace_mapMatrix g)
theorem IsGhostFiducialWith.overlap_mapMatrix {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s)
    (hs : IsGhostOverlapQuasiperiodic d s.normalizedCoefficient)
    (g : ComplexGaloisAutomorphism) (p : Fin d × Fin d) (hp : p ≠ 0) :
    overlap (g.mapMatrix P) p =
      g (ghostFiducialPrefactor d r : ℂ) *
        ((d : ℂ) * liveNormalizedCoefficient d s g (finPhaseSpaceToInt p)) := by
  let I := canonicalPhaseSpaceTransversal d
  have h0 : ((((r : ℂ) / (d : ℂ)) • (1 : (Matrix (Fin d) (Fin d) ℂ))) *
      (displacementOperator d p).conjTranspose).trace = 0 := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_conjTranspose,
      trace_displacementOperator]
    simp [hp]
  rw [overlap, hP.mapMatrix_eq_live_sum hs g I, Matrix.add_mul, Matrix.trace_add, h0, zero_add,
    Matrix.smul_mul, Matrix.trace_smul,
    trace_transversal_sum_mul_conjTranspose _
      (hs.liveSummand_respectsResidues s g) I p hp, smul_eq_mul]
theorem IsGhostFiducialWith.norm_overlap_mapMatrix {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s)
    (g : ComplexGaloisAutomorphism) (hg : LiveConversionCondition s g)
    (hr : 0 < r) (hrd : r < d) (p : Fin d × Fin d) (hp : p ≠ 0) :
    ‖overlap (g.mapMatrix P) p‖ =
      Real.sqrt ((r * (d - r) : ℝ) / (d ^ 2 - 1)) := by
  have hs := hP.normalizedCoefficient_quasiperiodic hr hrd
  have hmod : intPhaseSpaceMod d (finPhaseSpaceToInt p) ≠ 0 := by
    intro h
    refine hp ?_
    rw [← intPhaseSpaceToFin_finPhaseSpaceToInt d p, intPhaseSpaceToFin_eq_zero_iff]
    exact h
  rw [hP.overlap_mapMatrix hs g p hp, norm_mul, norm_mul,
    hg.norm_liveNormalizedCoefficient _ hmod, Complex.norm_natCast, mul_one,
    norm_map_ghostFiducialPrefactor_mul_dimension d r hr hrd g]
theorem IsGhostFiducialWith.mapMatrix_isFiducial {d r : ℕ} [NeZero d]
    {P : (Matrix (Fin d) (Fin d) ℂ)} {s : GhostFiducialData d}
    (hP : IsGhostFiducialWith r P s)
    (g : ComplexGaloisAutomorphism) (hg : LiveConversionCondition s g)
    (hr : 0 < r) (hrd : r < d) :
    IsFiducial r (g.mapMatrix P) := by
  refine isFiducial_of_overlap_norm r _
    ⟨⟨hP.mapMatrix_isHermitian g hg hr hrd, hP.mapMatrix_sq_eq_self g⟩,
      hP.rank_mapMatrix g⟩ hr hrd ?_
  intro p hp
  exact hP.norm_overlap_mapMatrix g hg hr hrd p hp
end SIC
end
end

import Conjectures.QuantumProblems.SicAllDimensions.P075
import Conjectures.QuantumProblems.SicAllDimensions.P076

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma principalSFPhase_convolution_identity (d : RankOneDimension)
    (p q : IntPhaseSpace) :
    standardRoot d ^ intSymplecticForm p
        (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) q) *
        (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (q - p) *
        (principalRankOneAdmissibleTuple d).sfPhase (principalA d) 0 =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
        (principalRankOneAdmissibleTuple d).sfPhase (principalA d) q *
        displacementPhase d ^ intSymplecticForm p q := by
  have hc : (principalRankOneAdmissibleTuple d).conductorRatio = 1 :=
    principalRankOneAdmissibleTuple_conductorRatio d
  let Q := principalOneSICForm d
  let e := intSymplecticForm p
    (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) q)
  let c := q 0 * p 1 + p 0 * q 1
  let t := intSymplecticForm p q
  have hs : sfSignExp d (q - p) + sfSignExp d 0 =
      sfSignExp d (-p) + sfSignExp d q - ((d + 1 : ℕ) : ℤ) * c := by
    simp [sfSignExp, c]
    ring
  have ha : 2 * e - Q.eval ((q - p) 0) ((q - p) 1) =
      (-Q.eval ((-p) 0) ((-p) 1) - Q.eval (q 0) (q 1) + t) + (d : ℤ) * t := by
    simp [e, t, intSymplecticForm, shiftZaunerAction, coe_principalU,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Q, principalOneSICForm, BinaryQF.eval]
    ring
  have he : Even (t - c) := by
    refine ⟨-(p 0 * q 1), ?_⟩
    simp [t, c, intSymplecticForm]
    ring
  have hphase := neg_one_zpow_mul_displacementPhase_zpow_eq d
    (sfSignExp d (q - p) + sfSignExp d 0)
    (sfSignExp d (-p) + sfSignExp d q)
    (2 * e - Q.eval ((q - p) 0) ((q - p) 1))
    (-Q.eval ((-p) 0) ((-p) 1) - Q.eval (q 0) (q 1) + t) c t hs ha (he.mul_left _)
  have hphase' :
      (-1 : ℂ) ^ (sfSignExp d (q - p) + sfSignExp d 0) *
          displacementPhase d ^ (2 * e - (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)) =
        (-1 : ℂ) ^ (sfSignExp d (-p) + sfSignExp d q) *
          displacementPhase d ^ (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1) -
            (principalOneSICForm d).eval (q 0) (q 1) + t) := by
    simpa only [Q] using hphase
  have hQ0 : (principalOneSICForm d).eval ((0 : IntPhaseSpace) 0)
      ((0 : IntPhaseSpace) 1) = 0 := by
    simp [principalOneSICForm, BinaryQF.eval]
  have homega : (displacementPhase d ^ 2) ^ e = displacementPhase d ^ (2 * e) := by
    change (displacementPhase d ^ (2 : ℤ)) ^ e = _
    rw [← zpow_mul]
  simp only [RankOneAdmissibleTuple.sfPhase_of_conductorRatio_eq_one _ hc,
    principalRankOneAdmissibleTuple_d, principalRankOneAdmissibleTuple_Q]
  rw [← displacementPhase_sq]
  rw [homega, hQ0, neg_zero, zpow_zero, mul_one]
  let E := Complex.exp (-Real.pi * Complex.I / 12 *
    (rademacherInvariant (principalA d) : ℂ))
  have hsignL : (-1 : ℂ) ^ sfSignExp d (q - p) * (-1 : ℂ) ^ sfSignExp d 0 =
      (-1 : ℂ) ^ (sfSignExp d (q - p) + sfSignExp d 0) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have hsignR : (-1 : ℂ) ^ sfSignExp d (-p) * (-1 : ℂ) ^ sfSignExp d q =
      (-1 : ℂ) ^ (sfSignExp d (-p) + sfSignExp d q) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have hrootL : displacementPhase d ^ (2 * e) *
      displacementPhase d ^ (-(principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)) =
      displacementPhase d ^ (2 * e - (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)) := by
    rw [show 2 * e - (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1) =
      2 * e + (-(principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)) by ring,
      zpow_add₀ (displacementPhase_ne_zero d)]
  have hrootR : displacementPhase d ^ (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1)) *
        displacementPhase d ^ (-(principalOneSICForm d).eval (q 0) (q 1)) *
          displacementPhase d ^ t =
      displacementPhase d ^ (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1) -
        (principalOneSICForm d).eval (q 0) (q 1) + t) := by
    rw [show -(principalOneSICForm d).eval ((-p) 0) ((-p) 1) -
        (principalOneSICForm d).eval (q 0) (q 1) + t =
      (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1) +
        (-(principalOneSICForm d).eval (q 0) (q 1))) + t by ring,
      zpow_add₀ (displacementPhase_ne_zero d), zpow_add₀ (displacementPhase_ne_zero d)]
  calc
    _ = E ^ 2 * ((-1 : ℂ) ^ (sfSignExp d (q - p) + sfSignExp d 0) *
        displacementPhase d ^ (2 * e - (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1))) := by
      rw [← hsignL, ← hrootL]
      dsimp only [E, e]
      ring
    _ = E ^ 2 * ((-1 : ℂ) ^ (sfSignExp d (-p) + sfSignExp d q) *
        displacementPhase d ^ (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1) -
          (principalOneSICForm d).eval (q 0) (q 1) + t)) := by rw [hphase']
    _ = _ := by
      rw [← hsignR, ← hrootR]
      dsimp only [E, t]
      ring
lemma principalSFPhase_transport (d : RankOneDimension)
    (p : IntPhaseSpace) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p =
      displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
        (principalRankOneAdmissibleTuple d).sfPhase (principalA d)
          (canonicalIntPhaseSpaceRep d p) := by
  have hmod := intPhaseSpaceMod_canonicalIntPhaseSpaceRep d p
  have htransport :=
    (principalRankOneAdmissibleTuple d).toAdmissibleTuple.sfPhase_transport
      (principalA d) (canonicalIntPhaseSpaceRep d p) p hmod.symm
  simpa only [RankOneAdmissibleTuple.toAdmissibleTuple_d,
    principalRankOneAdmissibleTuple_d,
    RankOneAdmissibleTuple.sfPhase_toAdmissibleTuple] using htransport
noncomputable def principalPhasedGhostOverlap (d : RankOneDimension)
    (p : IntPhaseSpace) : ℂ :=
  (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p *
    principalSFModularCocycleAd d p
lemma principalPhasedGhostOverlap_zero (d : RankOneDimension) :
    principalPhasedGhostOverlap d 0 = principalNormGhostOverlap d 0 := by
  exact sfPhase_mul_principalSFModularCocycleAdCanonical_zero d
lemma principalPhasedGhostOverlap_eq_overlap (d : RankOneDimension)
    (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p ≠ 0) :
    principalPhasedGhostOverlap d p = principalNormGhostOverlap d p := by
  let P := canonicalIntPhaseSpaceRep d p
  have hP0 : 0 ≤ P 0 := canonicalIntPhaseSpaceRep_nonneg (by omega) p 0
  have hP0' : P 0 < (d : ℤ) := canonicalIntPhaseSpaceRep_lt (by omega) p 0
  have hP1 : 0 ≤ P 1 := canonicalIntPhaseSpaceRep_nonneg (by omega) p 1
  have hP1' : P 1 < (d : ℤ) := canonicalIntPhaseSpaceRep_lt (by omega) p 1
  have hmod : intPhaseSpaceMod d P = intPhaseSpaceMod d p := by
    funext i
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (canonicalIntPhaseSpaceRep_emod d p i)
  have hPne : ¬(P 0 = 0 ∧ P 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hp
    funext i
    fin_cases i
    · simpa [intPhaseSpaceMod, h0] using (congrFun hmod 0).symm
    · simpa [intPhaseSpaceMod, h1] using (congrFun hmod 1).symm
  have hcanonical := sfPhase_mul_principalSFModularCocycleAdCanonical
    d d.property (P 0) (P 1) hP0 hP0' hP1 hP1' hPne
  have hPvec : ![P 0, P 1] = P := by
    funext i
    fin_cases i <;> rfl
  rw [hPvec] at hcanonical
  have hFc : principalSFModularCocycleAd d P =
      principalSFModularCocycleAdCanonical d (P 0) (P 1) := by
    unfold principalSFModularCocycleAd
    have hPP : canonicalIntPhaseSpaceRep d P = P :=
      canonicalIntPhaseSpaceRep_idem d p
    rw [hPP]
  have hF := principalSFModularCocycleAd_eq_of_modEq d P p hmod.symm
  rw [principalPhasedGhostOverlap, principalSFPhase_transport, hF, hFc, mul_assoc, hcanonical]
  rw [← principalNormGhostOverlap_canonRep d p hp]
  exact (principalNormGhostOverlap_transport d P p hmod.symm).symm
lemma principalSFPhase_ne_zero (d : RankOneDimension)
    (p : IntPhaseSpace) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p ≠ 0 := by
  simpa only [RankOneAdmissibleTuple.sfPhase_toAdmissibleTuple] using
    (principalRankOneAdmissibleTuple d).toAdmissibleTuple.sfPhase_ne_zero (principalA d) p
lemma principalPhasedGhostOverlap_ne_zero (d : RankOneDimension)
    (p : IntPhaseSpace) : principalPhasedGhostOverlap d p ≠ 0 :=
  mul_ne_zero (principalSFPhase_ne_zero d p)
    (principalSFModularCocycleAd_ne_zero d p)
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
private lemma principalPhasedGhostOverlap_autocorrelation (d : RankOneDimension)
    (hshift : IsPrincipalRealShift d 1) (p : IntPhaseSpace)
    (I : PhaseSpaceTransversal d) (hI0 : I.repr 0 = 0)
    (hIp : I.repr (intPhaseSpaceMod d p) = p)
    (hp : intPhaseSpaceMod d p ≠ 0) :
    (∑ q : PhaseSpaceMod d,
      displacementPhase d ^ intSymplecticForm p (I.repr q) *
        principalPhasedGhostOverlap d (I.repr q) /
          principalPhasedGhostOverlap d (I.repr q - p)) = 0 := by
  let ph := fun x : IntPhaseSpace =>
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) x
  let F := principalSFModularCocycleAd d
  have hconv := hshift.2 p I hI0 hIp
  rw [ite_eq_right hp] at hconv
  have hpoint (q : PhaseSpaceMod d) :
      displacementPhase d ^ intSymplecticForm p (I.repr q) *
          principalPhasedGhostOverlap d (I.repr q) /
            principalPhasedGhostOverlap d (I.repr q - p) =
        (ph 0 / ph (-p)) *
          (standardRoot d ^ intSymplecticForm p
              (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr q)) *
            F (I.repr q) * principalSFModularCocycleAdInv d (I.repr q - p)) := by
    rw [principalSFModularCocycleAdInv_eq_inv]
    change displacementPhase d ^ intSymplecticForm p (I.repr q) *
        (ph (I.repr q) * F (I.repr q)) /
          (ph (I.repr q - p) * F (I.repr q - p)) = _
    have hphase := principalSFPhase_convolution_identity d p (I.repr q)
    change standardRoot d ^ intSymplecticForm p
        (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr q)) *
          ph (I.repr q - p) * ph 0 =
        ph (-p) * ph (I.repr q) * displacementPhase d ^ intSymplecticForm p (I.repr q) at hphase
    have hratio : displacementPhase d ^ intSymplecticForm p (I.repr q) * ph (I.repr q) /
          ph (I.repr q - p) =
        (ph 0 / ph (-p)) *
          standardRoot d ^ intSymplecticForm p
            (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr q)) := by
      apply (div_eq_iff (principalSFPhase_ne_zero d (I.repr q - p))).2
      rw [show (ph 0 / ph (-p)) *
          standardRoot d ^ intSymplecticForm p
            (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr q)) *
          ph (I.repr q - p) =
        (ph 0 * standardRoot d ^ intSymplecticForm p
            (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr q)) *
          ph (I.repr q - p)) / ph (-p) by rw [div_eq_mul_inv]; ring]
      apply (eq_div_iff (principalSFPhase_ne_zero d (-p))).2
      calc
        _ = ph (-p) * ph (I.repr q) *
            displacementPhase d ^ intSymplecticForm p (I.repr q) := by ring
        _ = standardRoot d ^ intSymplecticForm p
              (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr q)) *
            ph (I.repr q - p) * ph 0 := hphase.symm
        _ = _ := by ring
    calc
      _ = (displacementPhase d ^ intSymplecticForm p (I.repr q) * ph (I.repr q) /
          ph (I.repr q - p)) * (F (I.repr q) / F (I.repr q - p)) := by
        field_simp [principalSFPhase_ne_zero d, principalSFModularCocycleAd_ne_zero d]
      _ = ((ph 0 / ph (-p)) *
          standardRoot d ^ intSymplecticForm p
            (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr q))) *
          (F (I.repr q) / F (I.repr q - p)) := by rw [hratio]
      _ = _ := by
        rw [div_eq_mul_inv]
        ring
  rw [Finset.sum_congr rfl fun q _ => hpoint q, ← Finset.mul_sum]
  unfold principalRealShiftConvolutionSum at hconv
  rw [hconv, mul_zero]
private lemma principalPhasedGhostOverlap_zero_add_inv_complex
    (d : RankOneDimension) :
    principalPhasedGhostOverlap d 0 + (principalPhasedGhostOverlap d 0)⁻¹ =
      -(((d : ℂ) - 2) * (Real.sqrt ((d : ℝ) + 1) : ℂ)) := by
  have hreal := principalNormGhostOverlapReal_zero_add_inv d
  have hcast : ((principalNormGhostOverlapReal d 0 : ℝ) : ℂ) =
      principalPhasedGhostOverlap d 0 := by
    rw [principalPhasedGhostOverlap_zero]
    exact ofReal_principalNormGhostOverlapReal d 0
  rw [← hcast, ← Complex.ofReal_inv, ← Complex.ofReal_add]
  exact_mod_cast hreal
lemma principalExcludedConvolution (d : RankOneDimension)
    (hshift : IsPrincipalRealShift d 1)
    (I : PhaseSpaceTransversal d) (hI0 : I.repr 0 = 0)
    (p : PhaseSpaceMod d) (hp : p ≠ 0) :
    (∑ q : PhaseSpaceMod d, if q = 0 ∨ q = p then 0 else
      displacementPhase d ^ intSymplecticForm (I.repr p) (I.repr q) *
        principalNormGhostOverlap d (I.repr p - I.repr q) *
        principalNormGhostOverlap d (I.repr q)) =
      ((d : ℂ) - 2) * (Real.sqrt ((d : ℝ) + 1) : ℂ) *
        principalNormGhostOverlap d (I.repr p) := by
  let P := I.repr p
  have hPmod : intPhaseSpaceMod d P = p := I.residue_repr p
  have hPne : intPhaseSpaceMod d P ≠ 0 := by rw [hPmod]; exact hp
  have hauto := principalPhasedGhostOverlap_autocorrelation d hshift P I hI0
    (by rw [hPmod]) hPne
  let A := principalPhasedGhostOverlap d 0 / principalPhasedGhostOverlap d (-P)
  let B := principalPhasedGhostOverlap d P / principalPhasedGhostOverlap d 0
  let E := fun q : PhaseSpaceMod d =>
    displacementPhase d ^ intSymplecticForm P (I.repr q) *
      principalNormGhostOverlap d (P - I.repr q) *
      principalNormGhostOverlap d (I.repr q)
  have hterm (q : PhaseSpaceMod d) :
      displacementPhase d ^ intSymplecticForm P (I.repr q) *
          principalPhasedGhostOverlap d (I.repr q) /
            principalPhasedGhostOverlap d (I.repr q - P) =
        (if q = 0 then A else 0) + (if q = p then B else 0) +
          (if q = 0 ∨ q = p then 0 else E q) := by
    by_cases hq0 : q = 0
    · subst q
      simp [A, hI0, intSymplecticForm, Ne.symm hp]
    by_cases hqp : q = p
    · subst q
      rw [ite_eq_right hq0, ite_eq_left rfl, ite_eq_left (Or.inr rfl), zero_add]
      simp only [P, sub_self]
      rw [show intSymplecticForm (I.repr p) (I.repr p) = 0 by
        simp [intSymplecticForm]
        ring, zpow_zero, one_mul]
      dsimp only [B]
      ring
    have hqne : intPhaseSpaceMod d (I.repr q) ≠ 0 := by
      rw [I.residue_repr]
      exact hq0
    have hdiffmod : intPhaseSpaceMod d (I.repr q - P) = q - p := by
      funext i
      have hq := congrFun (I.residue_repr q) i
      have hp' := congrFun hPmod i
      simpa [intPhaseSpaceMod] using congrArg₂ (· - ·) hq hp'
    have hdiffne : intPhaseSpaceMod d (I.repr q - P) ≠ 0 := by
      rw [hdiffmod]
      exact sub_ne_zero.mpr hqp
    have hμq := principalPhasedGhostOverlap_eq_overlap d (I.repr q) hqne
    have hμdiff := principalPhasedGhostOverlap_eq_overlap d (I.repr q - P) hdiffne
    have hrecip := principalNormGhostOverlap_reciprocal d (I.repr q - P) hdiffne
    have hneg : -(I.repr q - P) = P - I.repr q := by
      funext i
      simp
    rw [hneg] at hrecip
    have hinv : (principalNormGhostOverlap d (I.repr q - P))⁻¹ =
        principalNormGhostOverlap d (P - I.repr q) :=
      (eq_inv_of_mul_eq_one_right hrecip).symm
    rw [ite_eq_right hq0, ite_eq_right hqp, ite_eq_right (not_or_intro hq0 hqp), zero_add, hμq,
      hμdiff, div_eq_mul_inv, hinv]
    dsimp only [E]
    ring
  have hsum :
      (∑ q : PhaseSpaceMod d,
        displacementPhase d ^ intSymplecticForm P (I.repr q) *
          principalPhasedGhostOverlap d (I.repr q) /
            principalPhasedGhostOverlap d (I.repr q - P)) =
        A + B + ∑ q : PhaseSpaceMod d, if q = 0 ∨ q = p then 0 else E q := by
    rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    simp
  have hends : A + B =
      -(((d : ℂ) - 2) * (Real.sqrt ((d : ℝ) + 1) : ℂ)) *
        principalNormGhostOverlap d P := by
    have hμP := principalPhasedGhostOverlap_eq_overlap d P hPne
    have hnegP : intPhaseSpaceMod d (-P) ≠ 0 := by
      have hnegmod : intPhaseSpaceMod d (-P) = -(intPhaseSpaceMod d P) := by
        funext i
        simp [intPhaseSpaceMod]
      intro h
      apply hPne
      rw [hnegmod] at h
      exact neg_eq_zero.mp h
    have hμneg := principalPhasedGhostOverlap_eq_overlap d (-P) hnegP
    have hrecip := principalNormGhostOverlap_reciprocal d P hPne
    have hinv : principalNormGhostOverlap d (-P) =
        (principalNormGhostOverlap d P)⁻¹ := eq_inv_of_mul_eq_one_right hrecip
    have hνne := principalNormGhostOverlap_ne_zero d P
    have hμ0ne := principalPhasedGhostOverlap_ne_zero d 0
    dsimp only [A, B]
    rw [hμP, hμneg, hinv, div_inv_eq_mul, div_eq_mul_inv]
    calc
      _ = (principalPhasedGhostOverlap d 0 + (principalPhasedGhostOverlap d 0)⁻¹) *
          principalNormGhostOverlap d P := by ring
      _ = _ := by rw [principalPhasedGhostOverlap_zero_add_inv_complex d]
  rw [hsum] at hauto
  change (∑ q : PhaseSpaceMod d, if q = 0 ∨ q = p then 0 else E q) = _
  rw [show (∑ q : PhaseSpaceMod d, if q = 0 ∨ q = p then 0 else E q) = -(A + B) by
    linear_combination hauto]
  rw [hends]
  ring
private lemma principalGhostPrefactor_reduced (d : ℕ) (hd : 3 < d) :
    Real.sqrt (((1 : ℝ) * ((d : ℝ) - 1)) /
        ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1))) =
      1 / ((d : ℝ) * Real.sqrt ((d : ℝ) + 1)) := by
  have hdR : (3 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hd2m1 : (d : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
  have harg : ((1 : ℝ) * ((d : ℝ) - 1)) /
      ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) =
      1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) := by
    field_simp [hd0, hd1, hd2m1]
    ring
  rw [harg, Real.sqrt_div (by positivity), Real.sqrt_one,
    Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
lemma principalOverlapDisplacementSum_sq (d : RankOneDimension)
    (hshift : IsPrincipalRealShift d 1)
    (I : PhaseSpaceTransversal d) (hI0 : I.repr 0 = 0) :
    (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
        principalNormGhostOverlap d (I.repr q) • integerDisplacement d (I.repr q)) ^ 2 =
      ((d : ℂ) ^ 2 - 1) • (1 : (Matrix (Fin d) (Fin d) ℂ)) +
        (((d : ℂ) - 2) * (Real.sqrt ((d : ℝ) + 1) : ℂ)) •
          (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
            principalNormGhostOverlap d (I.repr q) • integerDisplacement d (I.repr q)) := by
  let w := principalNormGhostOverlap d
  have hw : RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => w p • integerDisplacement d p) := by
    intro p p' hmod hp
    dsimp only [w]
    rw [principalNormGhostOverlap_transport d p p' hmod,
      integerDisplacement_change_representative hmod, smul_smul]
    congr 1
    calc
      _ = principalNormGhostOverlap d p *
          (displacementPhase d ^ intSymplecticForm p' p *
            displacementPhase d ^ (-intSymplecticForm p' p)) := by ring
      _ = principalNormGhostOverlap d p := by
        rw [← zpow_add₀ (displacementPhase_ne_zero d), add_neg_cancel, zpow_zero, mul_one]
  exact transversalDisplacementSum_sq_eq_of_reciprocal w hw I hI0 _
    (fun p hp => principalNormGhostOverlap_reciprocal d p hp)
    (fun p hp => principalExcludedConvolution d hshift I hI0 p hp)
lemma principalGhostCandidate_expansion (d : RankOneDimension) :
    principalGhostCandidate d =
      ((1 : ℂ) / (d : ℂ)) • (1 : (Matrix (Fin d) (Fin d) ℂ)) +
        Real.sqrt (((1 : ℝ) * ((d : ℝ) - 1)) /
          ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1))) •
          ∑ q : PhaseSpaceMod d, if q = 0 then 0 else
            principalNormGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr q) •
              integerDisplacement d ((canonicalPhaseSpaceTransversal d).repr q) := by
  have hsum : (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
      (principalGhostFiducialData d).overlaps.normalized
          ((principalGhostFiducialData d).twistedIndex
            ((canonicalPhaseSpaceTransversal d).repr q)) •
        integerDisplacement d ((canonicalPhaseSpaceTransversal d).repr q)) =
      ∑ q : PhaseSpaceMod d, if q = 0 then 0 else
        principalNormGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr q) •
          integerDisplacement d ((canonicalPhaseSpaceTransversal d).repr q) := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q = 0
    · simp [hq]
    · rw [ite_eq_right hq, ite_eq_right hq]
      have hpull := congrFun (principalGhostFiducialData_integerPullback d)
        ((canonicalPhaseSpaceTransversal d).repr q)
      have hcoeff : (((principalGhostFiducialData d).overlaps.normalized
          ((principalGhostFiducialData d).twistedIndex
            ((canonicalPhaseSpaceTransversal d).repr q)) : ℝ) : ℂ) =
          principalNormGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr q) := by
        simpa [GhostOverlapData.integerPullback, GhostFiducialData.twistedIndex,
        principalGhostFiducialData, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hpull
      ext i j
      simp [hcoeff]
  rw [principalGhostCandidate, ghostFiducialMatrix]
  rw [hsum]
  congr 2
theorem principalGhostCandidate_idempotent_of_realShift (d : RankOneDimension)
    (hshift : IsPrincipalRealShift d 1) :
    principalGhostCandidate d ^ 2 = principalGhostCandidate d := by
  let I := canonicalPhaseSpaceTransversal d
  let S := ∑ q : PhaseSpaceMod d, if q = 0 then 0 else
    principalNormGhostOverlap d (I.repr q) • integerDisplacement d (I.repr q)
  have hI0 : I.repr 0 = 0 := by
    funext i
    simp [I, canonicalPhaseSpaceTransversal]
  have hSsq : S ^ 2 = ((d : ℂ) ^ 2 - 1) • (1 : (Matrix (Fin d) (Fin d) ℂ)) +
      (((d : ℂ) - 2) * (Real.sqrt ((d : ℝ) + 1) : ℂ)) • S := by
    exact principalOverlapDisplacementSum_sq d hshift I hI0
  have hexp := principalGhostCandidate_expansion d
  change principalGhostCandidate d =
      ((1 : ℂ) / (d : ℂ)) • (1 : (Matrix (Fin d) (Fin d) ℂ)) +
        Real.sqrt (((1 : ℝ) * ((d : ℝ) - 1)) /
          ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1))) • S at hexp
  rw [hexp, principalGhostPrefactor_reduced d d.property]
  let a : ℂ := (1 : ℂ) / (d : ℂ)
  let R : ℝ := Real.sqrt ((d : ℝ) + 1)
  let b : ℝ := 1 / ((d : ℝ) * R)
  change (a • (1 : (Matrix (Fin d) (Fin d) ℂ)) + b • S) ^ 2 =
    a • (1 : (Matrix (Fin d) (Fin d) ℂ)) + b • S
  let bc : ℂ := (b : ℂ)
  change (a • (1 : (Matrix (Fin d) (Fin d) ℂ)) + bc • S) ^ 2 =
    a • (1 : (Matrix (Fin d) (Fin d) ℂ)) + bc • S
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (d : ℕ))
  have hRpos : 0 < R := by
    dsimp only [R]
    exact Real.sqrt_pos.mpr (by positivity)
  have hR0r : R ≠ 0 := ne_of_gt hRpos
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR0r
  have hR2r : R ^ 2 = (d : ℝ) + 1 := by
    dsimp only [R]
    rw [Real.sq_sqrt (by positivity)]
  have hR2 : (R : ℂ) ^ 2 = (d : ℂ) + 1 := by exact_mod_cast hR2r
  have hbc : bc = 1 / ((d : ℂ) * (R : ℂ)) := by
    dsimp only [bc, b]
    push_cast
    rfl
  have ha0 : a ^ 2 + bc ^ 2 * ((d : ℂ) ^ 2 - 1) = a := by
    rw [hbc]
    dsimp only [a]
    field_simp [hd0, hR0]
    rw [hR2]
    ring
  have ha1 : 2 * a * bc + bc ^ 2 * (((d : ℂ) - 2) * (R : ℂ)) = bc := by
    rw [hbc]
    dsimp only [a]
    field_simp [hd0, hR0]
    ring
  exact smul_one_add_smul_sq_eq_self hSsq ha0 ha1
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def principalLiveUnitModulus : Prop :=
  ∀ d : RankOneDimension,
    ∃ g : ComplexGaloisAutomorphism,
      ∀ p : IntPhaseSpace, intPhaseSpaceMod d p ≠ 0 →
        ‖g (principalNormGhostOverlap d p)‖ = 1
private lemma principal_normalizedCoefficient (d : RankOneDimension) (p : IntPhaseSpace) :
    (principalGhostFiducialData d).normalizedCoefficient p =
      principalNormGhostOverlap d p := by
  rw [← principalGhostFiducialData_integerPullback d]
  simp [GhostFiducialData.normalizedCoefficient, GhostOverlapData.integerPullback,
    GhostFiducialData.twistedIndex, principalGhostFiducialData]
def principalLiveCandidate (d : RankOneDimension) (g : ComplexGaloisAutomorphism) :
    (Matrix (Fin d) (Fin d) ℂ) :=
  g.mapMatrix (principalGhostCandidate d)
theorem principalLiveCandidate_isFiducial (d : RankOneDimension)
    (g : ComplexGaloisAutomorphism)
    (hidem : principalGhostCandidate d ^ 2 = principalGhostCandidate d)
    (hg : ∀ p : IntPhaseSpace, intPhaseSpaceMod d p ≠ 0 →
      ‖g (principalNormGhostOverlap d p)‖ = 1) :
    IsFiducial 1 (principalLiveCandidate d g) := by
  have hghost := principalGhostCandidate_isGhostFiducialWith d hidem
  have hlive : LiveConversionCondition (principalGhostFiducialData d) g := by
    intro p hp
    rw [principal_normalizedCoefficient d]
    exact hg p hp
  simpa only [principalLiveCandidate] using
    hghost.mapMatrix_isFiducial g hlive one_pos (by omega)
theorem exists_rankOneFiducialAboveThree
    (hidem : ∀ d : RankOneDimension,
      principalGhostCandidate d ^ 2 = principalGhostCandidate d)
    (hlive : principalLiveUnitModulus) (d : ℕ) (hd : d > 3) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ P₀ : (Matrix (Fin d) (Fin d) ℂ), IsFiducial 1 P₀ := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨g, hg⟩ := hlive ⟨d, hd⟩
  exact ⟨principalLiveCandidate ⟨d, hd⟩ g,
    principalLiveCandidate_isFiducial ⟨d, hd⟩ g (hidem ⟨d, hd⟩) hg⟩
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma principalSFPhase_of_mod_eq_zero (d : RankOneDimension)
    (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p = 0) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) 0 := by
  have hcan : canonicalIntPhaseSpaceRep d p = 0 := by
    funext i
    have hzero : ((p i : ZMod d)) = 0 := congrFun hp i
    have hdvd : (d : ℤ) ∣ p i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hzero
    exact Int.emod_eq_zero_of_dvd hdvd
  rw [principalSFPhase_transport d p, hcan,
    show intSymplecticForm p 0 = 0 by simp [intSymplecticForm], zpow_zero, one_mul]
lemma principalPhasedGhostOverlap_of_mod_eq_zero (d : RankOneDimension)
    (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p = 0) :
    principalPhasedGhostOverlap d p = principalPhasedGhostOverlap d 0 := by
  have hF : principalSFModularCocycleAd d p = principalSFModularCocycleAd d 0 :=
    principalSFModularCocycleAd_eq_of_modEq d 0 p
      (by rw [hp]; funext i; simp [intPhaseSpaceMod])
  rw [principalPhasedGhostOverlap, principalPhasedGhostOverlap,
    principalSFPhase_of_mod_eq_zero d p hp, hF]
theorem principalRealShiftSummand_mul_eq (d : RankOneDimension)
    (lam : ℤ) (p q : IntPhaseSpace) :
    standardRoot d ^ intSymplecticForm p
        (shiftZaunerAction lam (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) q) *
        principalSFModularCocycleAd d q *
        principalSFModularCocycleAdInv d (q - p) *
        ((principalRankOneAdmissibleTuple d).sfPhase (principalA d)
            (0 : IntPhaseSpace) *
          principalPhasedGhostOverlap d (q - p)) =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
        displacementPhase d ^ ((2 * lam - 1) * intSymplecticForm p q) *
        principalPhasedGhostOverlap d q := by
  have hsym : intSymplecticForm p
      (shiftZaunerAction lam (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) q) =
      intSymplecticForm p
          (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) q) +
        (lam - 1) * intSymplecticForm p q := by
    have hact := shiftZaunerAction_add 1 (lam - 1)
      (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) q
    rw [show (1 : ℤ) + (lam - 1) = lam by ring] at hact
    rw [hact, intSymplecticForm_add_smul]
  have hphase := principalSFPhase_convolution_identity d p q
  have hxi : standardRoot d ^ ((lam - 1) * intSymplecticForm p q) *
      displacementPhase d ^ intSymplecticForm p q =
      displacementPhase d ^ ((2 * lam - 1) * intSymplecticForm p q) := by
    rw [← displacementPhase_sq]
    change (displacementPhase d ^ (2 : ℤ)) ^ ((lam - 1) * intSymplecticForm p q) * _ = _
    rw [← zpow_mul, ← zpow_add₀ (displacementPhase_ne_zero d)]
    congr 1
    ring
  have hcancel : (principalSFModularCocycleAd d (q - p))⁻¹ *
      principalSFModularCocycleAd d (q - p) = 1 :=
    inv_mul_cancel₀ (principalSFModularCocycleAd_ne_zero d (q - p))
  rw [principalSFModularCocycleAdInv_eq_inv, hsym, zpow_add₀ (standardRoot_ne_zero d),
    principalPhasedGhostOverlap, principalPhasedGhostOverlap]
  linear_combination (standardRoot d ^ intSymplecticForm p
        (shiftZaunerAction 1 (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) q) *
      standardRoot d ^ ((lam - 1) * intSymplecticForm p q) *
      principalSFModularCocycleAd d q *
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0 : IntPhaseSpace) *
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (q - p)) * hcancel +
    (standardRoot d ^ ((lam - 1) * intSymplecticForm p q) *
      principalSFModularCocycleAd d q) * hphase +
    ((principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) q *
      principalSFModularCocycleAd d q) * hxi
theorem principalRealShiftConvolutionSum_zero (d : RankOneDimension) (lam : ℤ)
    (I : PhaseSpaceTransversal d) :
    principalRealShiftConvolutionSum d lam I 0 = (d : ℂ) ^ 2 := by
  unfold principalRealShiftConvolutionSum
  have hterm (c : PhaseSpaceMod d) :
      (standardRoot d) ^ intSymplecticForm 0
          (shiftZaunerAction lam (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr c)) *
        principalSFModularCocycleAd d (I.repr c) *
        principalSFModularCocycleAdInv d (I.repr c - 0) = 1 := by
    rw [sub_zero, show intSymplecticForm 0
        (shiftZaunerAction lam (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr c)) = 0 by
      simp [intSymplecticForm], zpow_zero, one_mul, mul_comm]
    exact principalSFModularCocycleAdInv_mul_self d (I.repr c)
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (PhaseSpaceMod d) = d ^ 2 := by simp [PhaseSpaceMod]
  rw [hcard, nsmul_eq_mul, mul_one]
  push_cast
  ring
lemma principalRankOneAdmissibleTuple_towerDimension (d : ℕ) (hd : 3 < d) :
    (principalRankOneAdmissibleTuple
      ⟨d, hd⟩).toAdmissibleTuple.triple.towerDimension = d := by
  change ((principalRankOneAdmissibleTuple
    ⟨d, hd⟩).triple.toAdmissibleTriple).towerDimension = d
  rw [RankOneAdmissibleTriple.toAdmissibleTriple_towerDimension]
  have hdim := (principalRankOneAdmissibleTuple ⟨d, hd⟩).d_eq_dimension
  rw [principalRankOneAdmissibleTuple_d] at hdim
  exact hdim.symm
lemma isShiftCoprime_principal_one (d : ℕ) (hd : 3 < d) :
    (principalRankOneAdmissibleTuple ⟨d, hd⟩).IsShiftCoprime 1 := by
  unfold RankOneAdmissibleTuple.IsShiftCoprime AdmissibleTuple.IsShiftCoprime
  rw [principalRankOneAdmissibleTuple_towerDimension d hd,
    RankOneAdmissibleTuple.toAdmissibleTuple_d, principalRankOneAdmissibleTuple_d]
  exact ⟨1, -1, by ring⟩
end SIC
end
end

section
noncomputable section
namespace SIC
noncomputable def principalPhasedShiftSum (d : RankOneDimension)
    (lam : ℤ) (p : IntPhaseSpace) : ℂ :=
  ∑ c : PhaseSpaceMod d,
    displacementPhase d ^ ((2 * lam - 1) *
        intSymplecticForm p ((canonicalPhaseSpaceTransversal d).repr c)) *
      (principalPhasedGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr c) /
        principalPhasedGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr c - p))
theorem sfPhase_zero_mul_principalRealShiftConvolutionSum (d : RankOneDimension)
    (lam : ℤ) (I : PhaseSpaceTransversal d) (p : IntPhaseSpace) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0 : IntPhaseSpace) *
        principalRealShiftConvolutionSum d lam I p =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
        principalPhasedShiftSum d lam p := by
  rw [principalRealShiftConvolutionSum_eq_of_modEq d lam
    (canonicalPhaseSpaceTransversal d) I (rfl : intPhaseSpaceMod d p = intPhaseSpaceMod d p)]
  unfold principalRealShiftConvolutionSum principalPhasedShiftSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  set q := (canonicalPhaseSpaceTransversal d).repr c with hq
  have h := principalRealShiftSummand_mul_eq d lam p q
  have hν := principalPhasedGhostOverlap_ne_zero d (q - p)
  have hdiv : principalPhasedGhostOverlap d q /
        principalPhasedGhostOverlap d (q - p) *
        principalPhasedGhostOverlap d (q - p) =
      principalPhasedGhostOverlap d q :=
    div_mul_cancel₀ _ hν
  apply mul_right_cancel₀ hν
  linear_combination h -
    ((principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
      displacementPhase d ^ ((2 * lam - 1) * intSymplecticForm p q)) * hdiv
theorem principalPhasedShiftSum_of_mod_eq_zero (d : RankOneDimension)
    (lam : ℤ) (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p = 0) :
    principalPhasedShiftSum d lam p = (d : ℂ) ^ 2 := by
  have hph0 := principalSFPhase_ne_zero d (0 : IntPhaseSpace)
  have hphneg : (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0 : IntPhaseSpace) :=
    principalSFPhase_of_mod_eq_zero d (-p) (by rw [intPhaseSpaceMod_neg, hp]; simp)
  have hconv := sfPhase_zero_mul_principalRealShiftConvolutionSum d lam
    (canonicalPhaseSpaceTransversal d) p
  have hzero : intPhaseSpaceMod d p = intPhaseSpaceMod d (0 : IntPhaseSpace) := by
    rw [hp]
    funext i
    simp [intPhaseSpaceMod]
  rw [principalRealShiftConvolutionSum_eq_of_modEq d lam
      (canonicalPhaseSpaceTransversal d) (canonicalPhaseSpaceTransversal d) hzero,
    principalRealShiftConvolutionSum_zero d lam, hphneg] at hconv
  exact (mul_left_cancel₀ hph0 hconv).symm
theorem isPrincipalRealShift_iff_phasedShiftSum (d : RankOneDimension) (lam : ℤ) :
    IsPrincipalRealShift d lam ↔
      ((principalRankOneAdmissibleTuple d).IsShiftCoprime lam ∧
        ∀ p : IntPhaseSpace,
          principalPhasedShiftSum d lam p =
            if intPhaseSpaceMod d p = 0 then (d : ℂ) ^ 2 else 0) := by
  have hph0 := principalSFPhase_ne_zero d (0 : IntPhaseSpace)
  constructor
  · rintro ⟨hcop, hconv⟩
    refine ⟨hcop, fun p => ?_⟩
    by_cases hp0 : intPhaseSpaceMod d p = 0
    · rw [ite_eq_left hp0]
      exact principalPhasedShiftSum_of_mod_eq_zero d lam p hp0
    · rw [ite_eq_right hp0]
      set P := canonicalIntPhaseSpaceRep d p with hP
      have hPmod := intPhaseSpaceMod_canonicalIntPhaseSpaceRep d p
      have hraw := hconv P (canonicalPhaseSpaceTransversal d)
        (canonicalPhaseSpaceTransversal_repr_zero d)
        (by rw [hPmod, canonicalPhaseSpaceTransversal_repr_mod])
      rw [ite_eq_right (by rw [hPmod]; exact hp0)] at hraw
      have hswap : principalRealShiftConvolutionSum d lam
          (canonicalPhaseSpaceTransversal d) p =
          principalRealShiftConvolutionSum d lam (canonicalPhaseSpaceTransversal d) P :=
        principalRealShiftConvolutionSum_eq_of_modEq d lam
          (canonicalPhaseSpaceTransversal d) (canonicalPhaseSpaceTransversal d) hPmod.symm
      have hconv2 := sfPhase_zero_mul_principalRealShiftConvolutionSum d lam
        (canonicalPhaseSpaceTransversal d) p
      rw [hswap, hraw, mul_zero] at hconv2
      have hphneg := principalSFPhase_ne_zero d (-p)
      exact (mul_eq_zero.mp hconv2.symm).resolve_left hphneg
  · rintro ⟨hcop, hfin⟩
    refine ⟨hcop, fun p I hI0 hIp => ?_⟩
    have hconv2 := sfPhase_zero_mul_principalRealShiftConvolutionSum d lam I p
    rw [hfin p] at hconv2
    by_cases hp0 : intPhaseSpaceMod d p = 0
    · rw [ite_eq_left hp0] at hconv2 ⊢
      have hphneg : (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) =
          (principalRankOneAdmissibleTuple d).sfPhase (principalA d)
            (0 : IntPhaseSpace) :=
        principalSFPhase_of_mod_eq_zero d (-p) (by rw [intPhaseSpaceMod_neg, hp0]; simp)
      rw [hphneg] at hconv2
      exact mul_left_cancel₀ hph0 hconv2
    · rw [ite_eq_right hp0] at hconv2 ⊢
      rw [mul_zero] at hconv2
      exact (mul_eq_zero.mp hconv2).resolve_left hph0
def PrincipalFiniteShiftTCC : Prop :=
  ∀ d : RankOneDimension,
    ∀ p : IntPhaseSpace,
      principalPhasedShiftSum d 1 p =
        if intPhaseSpaceMod d p = 0 then (d : ℂ) ^ 2 else 0
theorem principalFiniteShiftTCC_iff :
    PrincipalFiniteShiftTCC ↔ PrincipalRealShiftTCC := by
  unfold PrincipalFiniteShiftTCC PrincipalRealShiftTCC
  constructor
  · intro h d
    exact (isPrincipalRealShift_iff_phasedShiftSum d 1).mpr
      ⟨isShiftCoprime_principal_one d d.property, h d⟩
  · intro h d
    exact ((isPrincipalRealShift_iff_phasedShiftSum d 1).mp (h d)).2
end SIC
end
end

import Conjectures.QuantumProblems.SicAllDimensions.P006
import Conjectures.QuantumProblems.SicAllDimensions.P070
import Conjectures.QuantumProblems.SicAllDimensions.P077
import Conjectures.QuantumProblems.SicAllDimensions.P080
import Conjectures.QuantumProblems.SicAllDimensions.P084
import Conjectures.QuantumProblems.SicAllDimensions.P085

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def principalDilogBridgePhase (d : ℕ) [NeZero d] (p : IntPhaseSpace) : ℂ :=
  (-1 : ℂ) ^ sfSignExp d p * displacementPhase d ^ (-(principalOneSICForm d).eval (p 0) (p 1))
theorem etaMultiplier_principalA_mul_sfPhase (d : RankOneDimension) (p : IntPhaseSpace) :
    etaMultiplier (principalA d) *
        (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p =
      principalDilogBridgePhase d p := by
  rw [RankOneAdmissibleTuple.sfPhase_of_conductorRatio_eq_one _
    (principalRankOneAdmissibleTuple_conductorRatio d)]
  change Complex.exp (Real.pi * Complex.I / 12 * (rademacherInvariant (principalA d) : ℂ)) *
      ((-1 : ℂ) ^ sfSignExp d p *
        Complex.exp (-Real.pi * Complex.I / 12 *
          (rademacherInvariant (principalA d) : ℂ)) *
        displacementPhase d ^ (-(principalOneSICForm d).eval (p 0) (p 1))) = _
  rw [show -Real.pi * Complex.I / 12 * (rademacherInvariant (principalA d) : ℂ) =
    -(Real.pi * Complex.I / 12 * (rademacherInvariant (principalA d) : ℂ)) by ring]
  rw [← mul_assoc, mul_left_comm, mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]
  rfl
theorem principalDilogBridgePhase_ne_zero (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    principalDilogBridgePhase d p ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (displacementPhase_ne_zero d))
theorem principalDilogBridgePhase_sq (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    principalDilogBridgePhase d p ^ 2 =
      (thetaCharacter (shiftRationalPoint d p) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)))⁻¹ := by
  rw [thetaCharacter_shiftRationalPoint_principalA d p]
  unfold principalDilogBridgePhase
  have hsign : ((-1 : ℂ) ^ sfSignExp d p) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    exact Even.neg_one_zpow ⟨sfSignExp d p, by ring⟩
  have hphase (n : ℤ) : (displacementPhase d ^ n) ^ 2 = standardRoot d ^ n := by
    calc
      _ = (displacementPhase d ^ 2) ^ n := by
        simp only [← zpow_natCast]
        rw [← zpow_mul, ← zpow_mul]
        congr 1
        ring
      _ = _ := by rw [displacementPhase_sq]
  rw [mul_pow, hsign, one_mul, hphase, zpow_neg]
private lemma bridgePhase_exponent (d : ℕ) (p q : IntPhaseSpace) :
    intSymplecticForm p q - (principalOneSICForm d).eval (q 0) (q 1) +
        (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1) =
      (principalOneSICForm d).eval (p 0) (p 1) +
        (d : ℤ) * (p 1 * q 0 + p 0 * q 1) -
        2 * (p 0 * q 0 + p 1 * q 1 + p 0 * q 1) := by
  simp only [intSymplecticForm, principalOneSICForm, BinaryQF.eval, Pi.sub_apply]
  ring
private lemma bridgePhase_sign (d : ℕ) (p q : IntPhaseSpace) :
    (-1 : ℂ) ^ (sfSignExp d q - sfSignExp d (q - p) +
        ((d + 1 : ℕ) : ℤ) * (p 1 * q 0 + p 0 * q 1)) =
      -(((-1 : ℂ) ^ sfSignExp d (-p))⁻¹) := by
  have h : sfSignExp d q - sfSignExp d (q - p) +
        ((d + 1 : ℕ) : ℤ) * (p 1 * q 0 + p 0 * q 1) =
      sfSignExp d (-p) + 1 +
        2 * (((d : ℤ) + 1) *
          (q 0 * p 1 + q 1 * p 0 - p 0 * p 1 + p 0 + p 1 - 1)) := by
    simp only [sfSignExp, Pi.sub_apply, Pi.neg_apply, Nat.cast_add, Nat.cast_one]
    ring
  rw [h, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have heven : Even (2 * (((d : ℤ) + 1) *
      (q 0 * p 1 + q 1 * p 0 - p 0 * p 1 + p 0 + p 1 - 1))) :=
    ⟨((d : ℤ) + 1) *
      (q 0 * p 1 + q 1 * p 0 - p 0 * p 1 + p 0 + p 1 - 1), by ring⟩
  rw [heven.neg_one_zpow, mul_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp only [zpow_one, mul_neg, mul_one]
  congr 1
  rw [← inv_zpow, inv_neg_one]
private lemma bridgePhase_quotient (x : ℂ) (hx : x ≠ 0) (a b c u v : ℤ) :
    x ^ a * (((-1 : ℂ) ^ u * x ^ b) / ((-1 : ℂ) ^ v * x ^ c)) =
      (-1 : ℂ) ^ (u - v) * x ^ (a + b - c) := by
  rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0),
    zpow_sub₀ hx, zpow_add₀ hx]
  have hs : (-1 : ℂ) ^ v ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hc : x ^ c ≠ 0 := zpow_ne_zero _ hx
  field_simp
private lemma bridgePhase_power (d : ℕ) [NeZero d] (p q : IntPhaseSpace) :
    displacementPhase d ^ (intSymplecticForm p q -
        (principalOneSICForm d).eval (q 0) (q 1) +
        (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)) =
      displacementPhase d ^ (principalOneSICForm d).eval (p 0) (p 1) *
        (-1 : ℂ) ^ (((d + 1 : ℕ) : ℤ) * (p 1 * q 0 + p 0 * q 1)) *
        standardRoot d ^ (-(p 0 * q 0 + p 1 * q 1 + p 0 * q 1)) := by
  have hx := displacementPhase_ne_zero d
  have htwo (n : ℤ) : displacementPhase d ^ (2 * n) = standardRoot d ^ n := by
    rw [zpow_mul]
    have h : displacementPhase d ^ (2 : ℤ) = standardRoot d :=
      (zpow_natCast (displacementPhase d) 2).trans (displacementPhase_sq d)
    rw [h]
  calc
    _ = displacementPhase d ^ ((principalOneSICForm d).eval (p 0) (p 1) +
        (d : ℤ) * (p 1 * q 0 + p 0 * q 1) -
        2 * (p 0 * q 0 + p 1 * q 1 + p 0 * q 1)) := by
      rw [bridgePhase_exponent]
    _ = _ := by
      rw [show (principalOneSICForm d).eval (p 0) (p 1) +
          (d : ℤ) * (p 1 * q 0 + p 0 * q 1) -
          2 * (p 0 * q 0 + p 1 * q 1 + p 0 * q 1) =
          (principalOneSICForm d).eval (p 0) (p 1) +
          (d : ℤ) * (p 1 * q 0 + p 0 * q 1) +
          2 * (-(p 0 * q 0 + p 1 * q 1 + p 0 * q 1)) by ring]
      rw [zpow_add₀ hx, zpow_add₀ hx, displacementPhase_zpow_d_mul, htwo]
private lemma bridgePhase_quotient_principal (d : ℕ) [NeZero d] (p q : IntPhaseSpace) :
    displacementPhase d ^ intSymplecticForm p q *
        (principalDilogBridgePhase d q / principalDilogBridgePhase d (q - p)) =
      (-1 : ℂ) ^ (sfSignExp d q - sfSignExp d (q - p)) *
        displacementPhase d ^ (intSymplecticForm p q -
          (principalOneSICForm d).eval (q 0) (q 1) +
          (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)) := by
  change displacementPhase d ^ intSymplecticForm p q *
    (((-1 : ℂ) ^ sfSignExp d q *
      displacementPhase d ^ (-(principalOneSICForm d).eval (q 0) (q 1))) /
      ((-1 : ℂ) ^ sfSignExp d (q - p) *
        displacementPhase d ^ (-(principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)))) = _
  convert bridgePhase_quotient (displacementPhase d) (displacementPhase_ne_zero d)
    (intSymplecticForm p q) (-(principalOneSICForm d).eval (q 0) (q 1))
    (-(principalOneSICForm d).eval ((q - p) 0) ((q - p) 1))
    (sfSignExp d q) (sfSignExp d (q - p)) using 1; ring_nf
theorem principalDilogBridgePhase_convolution (d : ℕ) [NeZero d]
    (p q : IntPhaseSpace) :
    displacementPhase d ^ intSymplecticForm p q *
        (principalDilogBridgePhase d q / principalDilogBridgePhase d (q - p)) =
      -(principalDilogBridgePhase d (-p))⁻¹ *
        standardRoot d ^ (-(p 0 * q 0 + p 1 * q 1 + p 0 * q 1)) := by
  let X := displacementPhase d
  let S := fun r : IntPhaseSpace => sfSignExp d r
  let Q := fun r : IntPhaseSpace => (principalOneSICForm d).eval (r 0) (r 1)
  let C : ℤ := p 1 * q 0 + p 0 * q 1
  let T : ℤ := p 0 * q 0 + p 1 * q 1 + p 0 * q 1
  have hpow : X ^ (intSymplecticForm p q - Q q + Q (q - p)) =
      X ^ Q p * (-1 : ℂ) ^ (((d + 1 : ℕ) : ℤ) * C) * standardRoot d ^ (-T) :=
    bridgePhase_power d p q
  have hsign : (-1 : ℂ) ^ (S q - S (q - p)) *
      (-1 : ℂ) ^ (((d + 1 : ℕ) : ℤ) * C) =
      -(((-1 : ℂ) ^ S (-p))⁻¹) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    exact bridgePhase_sign d p q
  calc
    _ = (-1 : ℂ) ^ (S q - S (q - p)) *
        X ^ (intSymplecticForm p q - Q q + Q (q - p)) :=
      bridgePhase_quotient_principal d p q
    _ = (-1 : ℂ) ^ (S q - S (q - p)) *
        (X ^ Q p * (-1 : ℂ) ^ (((d + 1 : ℕ) : ℤ) * C) *
          standardRoot d ^ (-T)) := by rw [hpow]
    _ = -(((-1 : ℂ) ^ S (-p))⁻¹) * (X ^ Q p * standardRoot d ^ (-T)) := by
      rw [← hsign]
      ring
    _ = _ := by
      dsimp [S, Q, T, X]
      rw [principalDilogBridgePhase, mul_inv_rev]
      simp only [Pi.neg_apply, BinaryQF.eval_neg, zpow_neg, inv_inv]
      ring
theorem principalDilogBridgePhase_of_mod_eq_zero (d : RankOneDimension)
    (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p = 0) :
    principalDilogBridgePhase d p = -1 := by
  have hconst : principalDilogBridgePhase d p = principalDilogBridgePhase d 0 := by
    calc
      _ = etaMultiplier (principalA d) *
            (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p :=
        (etaMultiplier_principalA_mul_sfPhase d p).symm
      _ = etaMultiplier (principalA d) *
            (principalRankOneAdmissibleTuple d).sfPhase (principalA d) 0 := by
        rw [principalSFPhase_of_mod_eq_zero d p hp]
      _ = _ := etaMultiplier_principalA_mul_sfPhase d 0
  rw [hconst]
  have hsign : sfSignExp d (0 : IntPhaseSpace) = 2 * (d : ℤ) + 1 := by
    simp [sfSignExp]
    ring
  simp [principalDilogBridgePhase, hsign, Odd.neg_one_zpow
    (show Odd (2 * (d : ℤ) + 1) from ⟨d, rfl⟩), principalOneSICForm, BinaryQF.eval]
theorem principalDilogValue_mul_phasedGhostOverlap (d : RankOneDimension)
    (p : IntPhaseSpace) :
    principalDilogValue d (shiftRationalPoint d p) * principalPhasedGhostOverlap d p =
      principalDilogBridgePhase d p := by
  by_cases hp : intPhaseSpaceMod d p = 0
  · have hoverlap : principalPhasedGhostOverlap d p =
        -(((Real.sqrt (principalJacobiFactor d) : ℝ) : ℂ))⁻¹ := by
      rw [principalPhasedGhostOverlap_of_mod_eq_zero d p hp,
        principalPhasedGhostOverlap_zero]
      rw [← ofReal_principalNormGhostOverlapReal d (0 : IntPhaseSpace),
        principalNormGhostOverlapReal_zero_eq d]
      push_cast
      rfl
    rw [principalDilogValue_shiftRationalPoint_eq_sqrt d d.property p hp,
      hoverlap, principalDilogBridgePhase_of_mod_eq_zero d p hp]
    have hsqrt : ((Real.sqrt (principalJacobiFactor d) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (principalJacobiFactor_pos d d.property))
    field_simp
  · rw [principalDilogValue_shiftRationalPoint d d.property p hp,
      principalPhasedGhostOverlap]
    have hc := principalSFModularCocycleAd_ne_zero d p
    calc
      _ = etaMultiplier (principalA d) *
            (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p := by
        field_simp
      _ = _ := etaMultiplier_principalA_mul_sfPhase d p
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
private lemma principalPhasedGhostOverlap_ratio_eq (d : RankOneDimension)
    (p q : IntPhaseSpace) :
    principalPhasedGhostOverlap d q / principalPhasedGhostOverlap d (q - p) =
      (principalDilogBridgePhase d q / principalDilogBridgePhase d (q - p)) *
        (principalDilogValue d (shiftRationalPoint d (q - p)) /
          principalDilogValue d (shiftRationalPoint d q)) := by
  have hmem (r : IntPhaseSpace) :
      principalA d ∈ gammaSubgroup (shiftRationalPoint d r) :=
    principalA_mem_gammaSubgroup_shiftRationalPoint d d.property r
  have hFq := principalDilogValue_ne_zero d d.property (hmem q)
  have hFqp := principalDilogValue_ne_zero d d.property (hmem (q - p))
  have hνqp := principalPhasedGhostOverlap_ne_zero d (q - p)
  have hζqp := principalDilogBridgePhase_ne_zero d (q - p)
  have hbq := principalDilogValue_mul_phasedGhostOverlap d q
  have hbqp := principalDilogValue_mul_phasedGhostOverlap d (q - p)
  calc
    _ = (principalDilogBridgePhase d q /
          principalDilogValue d (shiftRationalPoint d q)) /
        (principalDilogBridgePhase d (q - p) /
          principalDilogValue d (shiftRationalPoint d (q - p))) := by
      rw [← hbq, ← hbqp]
      field_simp
    _ = _ := by field_simp
private lemma principalPhasedShiftSummand_eq (d : RankOneDimension)
    (p q : IntPhaseSpace) :
    displacementPhase d ^ intSymplecticForm p q *
        (principalPhasedGhostOverlap d q /
          principalPhasedGhostOverlap d (q - p)) =
      -(principalDilogBridgePhase d (-p))⁻¹ *
        standardRoot d ^ (-(p 0 * q 0 + p 1 * q 1 + p 0 * q 1)) *
        thetaCharacter (shiftRationalPoint d q) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
        principalDilogValue d (shiftRationalPoint d (q - p)) *
        principalDilogValueMinus d (shiftRationalPoint d (-q)) := by
  rw [principalPhasedGhostOverlap_ratio_eq d p q]
  calc
    _ = (displacementPhase d ^ intSymplecticForm p q *
          (principalDilogBridgePhase d q / principalDilogBridgePhase d (q - p))) *
        (principalDilogValue d (shiftRationalPoint d (q - p)) *
          (principalDilogValue d (shiftRationalPoint d q))⁻¹) := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [principalDilogBridgePhase_convolution d p q,
        inv_principalDilogValue_shiftRationalPoint d d.property q]
      ring
private lemma principalDilogValueMinus_shift_neg_eq (d : RankOneDimension)
    (c : PhaseSpaceMod d) :
    principalDilogValueMinus d
        (shiftRationalPoint d (-(canonicalPhaseSpaceTransversal d).repr c)) =
      principalDilogValue d
        (shiftRationalPoint d (-(canonicalPhaseSpaceTransversal d).repr c)) -
        if c = 0 then (Real.sqrt (principalDilogOrder d) : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst c
    have hint : IsIntegralIndex (0 : Fin 2 → ℚ) := by
      intro i
      exact ⟨0, by simp⟩
    have hz : principalDilogValueMinus d 0 = principalDilogValue d 0 -
        (Real.sqrt (principalDilogOrder d) : ℂ) := by
      rw [principalDilogValueMinus_of_isIntegralIndex d hint,
        principalDilogValue_of_isIntegralIndex d hint]
      have h := sqrt_principalJacobiFactor_sub_inv d d.property
      have h' : (Real.sqrt (principalJacobiFactor d))⁻¹ =
          Real.sqrt (principalJacobiFactor d) - Real.sqrt (principalDilogOrder d) := by
        linarith
      exact_mod_cast h'
    simpa [shiftRationalPoint] using hz
  · have hmod : intPhaseSpaceMod d (-(canonicalPhaseSpaceTransversal d).repr c) ≠ 0 := by
      rw [intPhaseSpaceMod_neg, (canonicalPhaseSpaceTransversal d).residue_repr]
      simpa using hc
    rw [principalDilogValueMinus_of_not_isIntegralIndex d
      (not_isIntegralIndex_shiftRationalPoint d (by omega) hmod)]
    simp [hc]
private lemma principalDilogConvolution_correction_sum (d : ℕ) [NeZero d]
    (p : IntPhaseSpace) :
    (∑ c : PhaseSpaceMod d,
      standardRoot d ^
          (-(p 0 * (canonicalPhaseSpaceTransversal d).repr c 0 +
            p 1 * (canonicalPhaseSpaceTransversal d).repr c 1 +
            p 0 * (canonicalPhaseSpaceTransversal d).repr c 1)) *
        (thetaCharacter (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c))
          (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
          (principalDilogValue d
            (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c - p)) *
            if c = 0 then (Real.sqrt (principalDilogOrder d) : ℂ) else 0))) =
      (Real.sqrt (principalDilogOrder d) : ℂ) *
        principalDilogValue d (shiftRationalPoint d (-p)) := by
  have hχzero : thetaCharacter (shiftRationalPoint d (0 : IntPhaseSpace))
      (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
    apply thetaCharacter_of_isIntegralIndex
    intro i
    exact ⟨0, by simp [shiftRationalPoint]⟩
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    canonicalPhaseSpaceTransversal_repr_zero, Pi.zero_apply, mul_zero, add_zero, neg_zero,
    zpow_zero, one_mul, zero_sub, hχzero]
  ring
theorem principalPhasedShiftSum_one_eq (d : RankOneDimension) (p : IntPhaseSpace) :
    principalPhasedShiftSum d 1 p =
      -(principalDilogBridgePhase d (-p))⁻¹ *
        ((∑ c : PhaseSpaceMod d,
          standardRoot d ^
              (-(p 0 * (canonicalPhaseSpaceTransversal d).repr c 0 +
                p 1 * (canonicalPhaseSpaceTransversal d).repr c 1 +
                p 0 * (canonicalPhaseSpaceTransversal d).repr c 1)) *
            thetaCharacter (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c))
              (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
            principalDilogValue d
              (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c - p)) *
            principalDilogValue d
              (shiftRationalPoint d (-(canonicalPhaseSpaceTransversal d).repr c))) -
      (Real.sqrt (principalDilogOrder d) : ℂ) *
            principalDilogValue d (shiftRationalPoint d (-p))) := by
  unfold principalPhasedShiftSum
  simp only [show (2 * (1 : ℤ) - 1) = 1 by norm_num, one_mul]
  simp_rw [principalPhasedShiftSummand_eq d p]
  simp_rw [principalDilogValueMinus_shift_neg_eq d]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  rw [principalDilogConvolution_correction_sum d p]
  ring
private lemma principalDilogConvolution_reindex_phase (d : ℕ) [NeZero d]
    (p : IntPhaseSpace) (c : PhaseSpaceMod d) :
    let q := (canonicalPhaseSpaceTransversal d).repr c
    let q' := (canonicalPhaseSpaceTransversal d).repr (-c)
    standardRoot d ^ (-(p 0 * q' 0 + p 1 * q' 1 + p 0 * q' 1)) =
      standardRoot d ^ (-(p 0 * (-q) 0 + p 1 * (-q) 1 + p 0 * (-q) 1)) := by
  dsimp
  let q := (canonicalPhaseSpaceTransversal d).repr c
  let q' := (canonicalPhaseSpaceTransversal d).repr (-c)
  have hq : intPhaseSpaceMod d q' = intPhaseSpaceMod d (-q) := by
    simp only [q, q', (canonicalPhaseSpaceTransversal d).residue_repr,
      intPhaseSpaceMod_neg]
  obtain ⟨a, ha⟩ := exists_eq_add_smul_of_intPhaseSpaceMod_eq d hq
  subst q'
  apply standardRoot_zpow_eq_of_dvd_sub
  refine ⟨-(p 0 * a 0 + p 1 * a 1 + p 0 * a 1), ?_⟩
  rw [ha]
  simp only [q, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring
private lemma principalDilogConvolution_reindex_factors (d : RankOneDimension)
    (p q q' : IntPhaseSpace) (hq : intPhaseSpaceMod d q' = intPhaseSpaceMod d (-q)) :
    thetaCharacter (shiftRationalPoint d q') (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
        principalDilogValue d (shiftRationalPoint d (q' - p)) *
        principalDilogValue d (shiftRationalPoint d (-q')) =
      principalDilogValue d (shiftRationalPoint d q) *
        principalDilogValue d (shiftRationalPoint d (-p - q)) *
        thetaCharacter (shiftRationalPoint d q) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have hshift : intPhaseSpaceMod d (q' - p) = intPhaseSpaceMod d (-q - p) := by
    funext i
    have hi := congrFun hq i
    simpa [intPhaseSpaceMod, Pi.sub_apply] using
      congrArg (fun x : ZMod d => x - (p i : ZMod d)) hi
  have hneg : intPhaseSpaceMod d (-q') = intPhaseSpaceMod d q := by
    rw [intPhaseSpaceMod_neg, hq, intPhaseSpaceMod_neg, neg_neg]
  have hχ := thetaCharacter_shiftRationalPoint_principalA_congr d hq
  have hχneg : thetaCharacter (shiftRationalPoint d (-q))
      (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      thetaCharacter (shiftRationalPoint d q) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [shiftRationalPoint_neg]
    apply thetaCharacter_neg (principalA d)
    exact principalA_mem_gammaSubgroup_shiftRationalPoint d d.property q
  have hFshift := principalDilogValue_shiftRationalPoint_congr d d.property hshift
  have hFneg := principalDilogValue_shiftRationalPoint_congr d d.property hneg
  have hswap : -q - p = -p - q := by
    funext i
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [hχ, hχneg, hFshift, hFneg, hswap]
  ring
private lemma principalDilogConvolution_reindex_term (d : RankOneDimension)
    (p : IntPhaseSpace) (c : PhaseSpaceMod d) :
    let q := (canonicalPhaseSpaceTransversal d).repr c
    let q' := (canonicalPhaseSpaceTransversal d).repr (-c)
    standardRoot d ^ (-(p 0 * q' 0 + p 1 * q' 1 + p 0 * q' 1)) *
        thetaCharacter (shiftRationalPoint d q') (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
        principalDilogValue d (shiftRationalPoint d (q' - p)) *
        principalDilogValue d (shiftRationalPoint d (-q')) =
      principalDilogValue d (shiftRationalPoint d q) *
        principalDilogValue d (shiftRationalPoint d (-p - q)) *
        thetaCharacter (shiftRationalPoint d q) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
        standardRoot d ^
          (-((-p) 0 * q 0 + (-p) 1 * q 1 + (-p) 0 * q 1)) := by
  dsimp
  let q := (canonicalPhaseSpaceTransversal d).repr c
  let q' := (canonicalPhaseSpaceTransversal d).repr (-c)
  have hq : intPhaseSpaceMod d q' = intPhaseSpaceMod d (-q) := by
    simp only [q, q', (canonicalPhaseSpaceTransversal d).residue_repr,
      intPhaseSpaceMod_neg]
  have hω := principalDilogConvolution_reindex_phase d p c
  have hfactor := principalDilogConvolution_reindex_factors d p q q' hq
  have hexp : -(p 0 * (-q) 0 + p 1 * (-q) 1 + p 0 * (-q) 1) =
      -((-p) 0 * q 0 + (-p) 1 * q 1 + (-p) 0 * q 1) := by
    simp only [Pi.neg_apply]; ring
  change _ = principalDilogValue d (shiftRationalPoint d q) *
      principalDilogValue d (shiftRationalPoint d (-p - q)) *
      thetaCharacter (shiftRationalPoint d q) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
      standardRoot d ^ (-((-p) 0 * q 0 + (-p) 1 * q 1 + (-p) 0 * q 1))
  rw [hω, hexp]
  conv_lhs => arg 1; rw [mul_assoc]
  rw [mul_assoc, hfactor]
  ring
private lemma principalDilogConvolution_reindex_sum (d : RankOneDimension)
    (p : IntPhaseSpace) :
    (∑ c : PhaseSpaceMod d,
      standardRoot d ^
          (-(p 0 * (canonicalPhaseSpaceTransversal d).repr c 0 +
            p 1 * (canonicalPhaseSpaceTransversal d).repr c 1 +
            p 0 * (canonicalPhaseSpaceTransversal d).repr c 1)) *
        thetaCharacter (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c))
          (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
        principalDilogValue d
          (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c - p)) *
        principalDilogValue d
          (shiftRationalPoint d (-(canonicalPhaseSpaceTransversal d).repr c))) =
    ∑ c : PhaseSpaceMod d,
      principalDilogValue d (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c)) *
        principalDilogValue d
          (shiftRationalPoint d (-p - (canonicalPhaseSpaceTransversal d).repr c)) *
        thetaCharacter (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c))
          (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
        standardRoot d ^
          (-((-p) 0 * (canonicalPhaseSpaceTransversal d).repr c 0 +
            (-p) 1 * (canonicalPhaseSpaceTransversal d).repr c 1 +
            (-p) 0 * (canonicalPhaseSpaceTransversal d).repr c 1)) := by
  let f : PhaseSpaceMod d → ℂ := fun c =>
    standardRoot d ^
        (-(p 0 * (canonicalPhaseSpaceTransversal d).repr c 0 +
          p 1 * (canonicalPhaseSpaceTransversal d).repr c 1 +
          p 0 * (canonicalPhaseSpaceTransversal d).repr c 1)) *
      thetaCharacter (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c))
        (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
      principalDilogValue d
        (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c - p)) *
      principalDilogValue d
        (shiftRationalPoint d (-(canonicalPhaseSpaceTransversal d).repr c))
  change (∑ c, f c) = _
  calc
    _ = ∑ c, f (-c) := (Equiv.sum_comp (Equiv.neg (PhaseSpaceMod d)) f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      exact principalDilogConvolution_reindex_term d p c
theorem principalDilogConvolutionConj_sum_neg (d : RankOneDimension) (p : IntPhaseSpace) :
    (∑ c : PhaseSpaceMod d,
        standardRoot d ^
            (-(p 0 * (canonicalPhaseSpaceTransversal d).repr c 0 +
              p 1 * (canonicalPhaseSpaceTransversal d).repr c 1 +
              p 0 * (canonicalPhaseSpaceTransversal d).repr c 1)) *
          thetaCharacter (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c))
            (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
          principalDilogValue d
            (shiftRationalPoint d ((canonicalPhaseSpaceTransversal d).repr c - p)) *
          principalDilogValue d
            (shiftRationalPoint d (-(canonicalPhaseSpaceTransversal d).repr c))) -
        (Real.sqrt (principalDilogOrder d) : ℂ) *
          principalDilogValue d (shiftRationalPoint d (-p)) =
      if intPhaseSpaceMod d p = 0 then (d : ℂ) ^ 2 else 0 := by
  have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (d : ℕ))
  have hconj := principalDilogConvolutionConj d (-p)
  field_simp [hdne] at hconj
  have hsqrt : (Real.sqrt (principalDilogOrder d) : ℂ) =
      (d : ℂ) * (Real.sqrt ((d : ℝ) - 3) : ℂ) :=
    ofReal_sqrt_principalDilogOrder d d.property
  rw [principalDilogConvolution_reindex_sum d p, hconj, hsqrt]
  by_cases hp : intPhaseSpaceMod d p = 0
  · have hpneg : intPhaseSpaceMod d (-p) = 0 := by
      rw [intPhaseSpaceMod_neg, hp, neg_zero]
    simp only [hp, hpneg, ite_true]
    ring
  · have hpneg : intPhaseSpaceMod d (-p) ≠ 0 := by
      intro hn
      rw [intPhaseSpaceMod_neg] at hn
      exact hp (neg_eq_zero.mp hn)
    simp only [hp, hpneg, ite_false]
    ring
theorem principalFiniteShiftTCC : PrincipalFiniteShiftTCC := by
  intro d p
  rw [principalPhasedShiftSum_one_eq d p,
    principalDilogConvolutionConj_sum_neg d p]
  by_cases hp : intPhaseSpaceMod d p = 0
  · have hpneg : intPhaseSpaceMod d (-p) = 0 := by
      rw [intPhaseSpaceMod_neg, hp, neg_zero]
    simp only [hp, ite_true, principalDilogBridgePhase_of_mod_eq_zero d (-p) hpneg]
    norm_num
  · simp only [hp, ite_false]
    ring
theorem principalRealShiftTCC : PrincipalRealShiftTCC :=
  principalFiniteShiftTCC_iff.mp principalFiniteShiftTCC
theorem isPrincipalRealShift_one (d : RankOneDimension) : IsPrincipalRealShift d 1 :=
  principalRealShiftTCC d
end SIC
end
end

section
noncomputable section
namespace SIC
theorem principalShiftElement_notMem (d : RankOneDimension) {p : IntPhaseSpace}
    (hp : intPhaseSpaceMod d p ≠ 0) :
    principalShiftElement d p ∉ (principalPseudolattice d).submodule := by
  rw [← (principalPseudolattice d).isIntegralIndex_characteristic_iff,
    characteristic_principalShiftElement]
  exact not_isIntegralIndex_shiftRationalPoint d (by omega) hp
theorem norm_map_principalDilogBridgePhase (d : RankOneDimension) (τ : ComplexGaloisAutomorphism)
    (p : IntPhaseSpace) :
    ‖τ (principalDilogBridgePhase d p)‖ = 1 := by
  apply norm_eq_one_of_norm_pow_eq_one (by decide : (2 : ℕ) ≠ 0)
  rw [← map_pow, principalDilogBridgePhase_sq, map_inv₀, norm_inv,
    norm_map_thetaCharacter, inv_one]
theorem norm_map_principalNormGhostOverlap (d : RankOneDimension)
    {τ : ComplexGaloisAutomorphism} (hτ : SwitchesSqrt τ (NumberField.discr (RankOneField d)))
    {p : IntPhaseSpace} (hp : intPhaseSpaceMod d p ≠ 0) :
    ‖τ (principalNormGhostOverlap d p)‖ = 1 := by
  have hmove := (rankOneRealQuadraticFieldData d).exists_map_realEmbeddingAt_ne_of_switchesSqrt hτ
  have hF : ‖τ (principalDilogValue d (shiftRationalPoint d p))‖ = 1 := by
    rw [← pseudolatticeDilog_principalShiftElement]
    exact pseudolatticeDilog_norm_map_eq_one (principalPseudolattice_isPeriod d) τ hmove
      (mul_principalShiftElement_mem d p) (principalShiftElement_notMem d hp)
  have hbridge := congrArg (fun z : ℂ => ‖τ z‖)
    (principalDilogValue_mul_phasedGhostOverlap d p)
  rw [map_mul, norm_mul, hF, one_mul, norm_map_principalDilogBridgePhase] at hbridge
  rw [← principalPhasedGhostOverlap_eq_overlap d p hp]
  exact hbridge
end SIC
end
end

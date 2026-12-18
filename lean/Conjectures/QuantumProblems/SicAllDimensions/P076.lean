import Conjectures.QuantumProblems.SicAllDimensions.P071
import Conjectures.QuantumProblems.SicAllDimensions.P075

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Real
namespace SIC
lemma sqrt_principalJacobiFactor_add_inv (d : ℕ) (hd : 3 < d) :
    Real.sqrt (principalJacobiFactor d) + (Real.sqrt (principalJacobiFactor d))⁻¹ =
      ((d : ℝ) - 2) * Real.sqrt ((d : ℝ) + 1) := by
  have hjpos := principalJacobiFactor_pos d hd
  have hdreal : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hspos : 0 < Real.sqrt (principalJacobiFactor d) := Real.sqrt_pos.mpr hjpos
  have hsq : Real.sqrt (principalJacobiFactor d) ^ 2 = principalJacobiFactor d :=
    Real.sq_sqrt (le_of_lt hjpos)
  have hd1 : Real.sqrt ((d : ℝ) + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hd1pos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hleft : 0 ≤ Real.sqrt (principalJacobiFactor d) +
      (Real.sqrt (principalJacobiFactor d))⁻¹ := by positivity
  have hright : 0 ≤ ((d : ℝ) - 2) * Real.sqrt ((d : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
    positivity
  have hsum := principalJacobiFactor_add_inv d hd
  have hsquares : (Real.sqrt (principalJacobiFactor d) +
      (Real.sqrt (principalJacobiFactor d))⁻¹) ^ 2 =
      (((d : ℝ) - 2) * Real.sqrt ((d : ℝ) + 1)) ^ 2 := by
    have hinv : (Real.sqrt (principalJacobiFactor d))⁻¹ ^ 2 = (principalJacobiFactor d)⁻¹ := by
      rw [inv_pow, hsq]
    have hmul : Real.sqrt (principalJacobiFactor d) *
        (Real.sqrt (principalJacobiFactor d))⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hspos)
    rw [mul_pow, hd1, add_sq, hsq, hinv, mul_assoc, hmul]
    linarith [hsum]
  nlinarith [hsquares, hleft, hright]
lemma principalTripleDoubleSine_zero (d : ℕ) :
    principalTripleDoubleSine d 0 0 = (doubleSine' 1 (principalRoot d) ^ 3)⁻¹ := by
  have harg : principalDoubleSineArg d 0 0 = 1 := by
    simp [principalDoubleSineArg]
  have hthird : principalThirdIndex d 0 0 = 0 := by
    simp [principalThirdIndex]
  have hsign : principalSignExp d 0 0 = 0 := by
    simp [principalSignExp]
  rw [principalTripleDoubleSine, hthird, hsign, harg]
  ring
lemma principalNormGhostOverlap_zero (d : ℕ) [NeZero d] :
    principalNormGhostOverlap d 0 = -(((doubleSine' 1 (principalRoot d) ^ 3)⁻¹ : ℝ) : ℂ) := by
  have hcanon : canonicalIntPhaseSpaceRep d (0 : IntPhaseSpace) = 0 := by
    funext i
    simp [canonicalIntPhaseSpaceRep]
  have hmod : intPhaseSpaceMod d (0 : IntPhaseSpace) = 0 := by
    funext i
    simp [intPhaseSpaceMod]
  rw [principalNormGhostOverlap_of_mod_eq_zero d hmod, hcanon]
  have hsymp : intSymplecticForm (0 : IntPhaseSpace) (0 : IntPhaseSpace) = 0 := by
    simp [intSymplecticForm]
  rw [hsymp, zpow_zero, one_mul, show (0 : IntPhaseSpace) 0 = 0 from rfl,
    show (0 : IntPhaseSpace) 1 = 0 from rfl, principalTripleDoubleSine_zero]
lemma principalNormGhostOverlapReal_zero (d : ℕ) [NeZero d] :
    principalNormGhostOverlapReal d 0 = -(doubleSine' 1 (principalRoot d) ^ 3)⁻¹ := by
  have h := principalNormGhostOverlap_zero d
  rw [principalNormGhostOverlapReal, h, Complex.neg_re, Complex.ofReal_re]
theorem sfPhase_zero_mul_sigmaSBase_zero_cube (d : RankOneDimension) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0 : IntPhaseSpace) *
        sigmaSBase 0 (principalRoot d) ^ 3 =
      principalNormGhostOverlap d (0 : IntPhaseSpace) := by
  have hc : (principalRankOneAdmissibleTuple d).conductorRatio = 1 :=
    principalRankOneAdmissibleTuple_conductorRatio d
  rw [RankOneAdmissibleTuple.sfPhase_of_conductorRatio_eq_one _ hc]
  simp only [principalRankOneAdmissibleTuple_d, principalRankOneAdmissibleTuple_Q]
  have hsign : sfSignExp d (0 : IntPhaseSpace) = 2 * (d : ℤ) + 1 := by
    simp only [sfSignExp, show (0 : IntPhaseSpace) 0 = 0 from rfl,
      show (0 : IntPhaseSpace) 1 = 0 from rfl]
    ring
  have heval :
      (principalOneSICForm d).eval ((0 : IntPhaseSpace) 0) ((0 : IntPhaseSpace) 1) = 0 := by
    simp [BinaryQF.eval, principalOneSICForm]
  rw [hsign, heval, neg_zero, zpow_zero, mul_one]
  have hodd : (-1 : ℂ) ^ (2 * (d : ℤ) + 1) = -1 := by
    rw [zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), zpow_mul]
    norm_num
  rw [hodd, rademacherInvariant_principalA d d.property, principalNormGhostOverlap_zero d]
  have hτ0 : (principalRoot d : ℝ) ≠ 0 := ne_of_gt (principalRoot_pos d d.property)
  have hcast : (-π * Complex.I / 12 * ((3 * (d : ℚ) - 12 : ℚ) : ℂ)) =
      -π * Complex.I / 12 * (3 * (d : ℂ) - 12) := by push_cast; ring
  rw [hcast]
  have hSB : sigmaSBase 0 (principalRoot d) =
      Complex.exp (π * Complex.I / (12 * (principalRoot d : ℂ)) *
          ((principalRoot d : ℂ) ^ 2 - 3 * (principalRoot d : ℂ) + 1)) /
        (doubleSine' 1 (principalRoot d) : ℂ) := by
    rw [sigmaSBase, sfExpArg, faddeevSExpArg]
    norm_num
  rw [hSB, div_pow, ← Complex.exp_nat_mul]
  have hquad : (principalRoot d : ℂ) ^ 2 - ((d : ℂ) - 1) * (principalRoot d : ℂ) + 1 = 0 := by
    exact_mod_cast principalRoot_satisfies_quadratic d d.property
  have hexp0 : -π * Complex.I / 12 * (3 * (d : ℂ) - 12) +
      (3 : ℕ) * (π * Complex.I / (12 * (principalRoot d : ℂ)) *
        ((principalRoot d : ℂ) ^ 2 - 3 * (principalRoot d : ℂ) + 1)) = 0 := by
    have hτ0' : (principalRoot d : ℂ) ≠ 0 := by exact_mod_cast hτ0
    field_simp
    linear_combination (3 * π * Complex.I) * hquad
  have hcombine : Complex.exp (-π * Complex.I / 12 * (3 * (d : ℂ) - 12)) *
      Complex.exp ((3 : ℕ) * (π * Complex.I / (12 * (principalRoot d : ℂ)) *
        ((principalRoot d : ℂ) ^ 2 - 3 * (principalRoot d : ℂ) + 1))) = 1 := by
    rw [← Complex.exp_add, hexp0, Complex.exp_zero]
  rw [show (-1 : ℂ) * Complex.exp (-π * Complex.I / 12 * (3 * (d : ℂ) - 12)) *
        (Complex.exp ((3 : ℕ) * (π * Complex.I / (12 * (principalRoot d : ℂ)) *
            ((principalRoot d : ℂ) ^ 2 - 3 * (principalRoot d : ℂ) + 1))) /
          (doubleSine' 1 (principalRoot d) : ℂ) ^ 3) =
      -(Complex.exp (-π * Complex.I / 12 * (3 * (d : ℂ) - 12)) *
          Complex.exp ((3 : ℕ) * (π * Complex.I / (12 * (principalRoot d : ℂ)) *
            ((principalRoot d : ℂ) ^ 2 - 3 * (principalRoot d : ℂ) + 1)))) /
        (doubleSine' 1 (principalRoot d) : ℂ) ^ 3
      from by ring]
  rw [hcombine]
  push_cast
  ring
theorem doubleSine'_one_principalRoot_pow_three (d : ℕ) (hd : 3 < d) :
    doubleSine' 1 (principalRoot d) ^ 3 = Real.sqrt (principalJacobiFactor d) := by
  have hrho : 0 < principalRoot d := principalRoot_pos d hd
  have hsqrt_cube : Real.sqrt (principalRoot d ^ 3) =
      Real.sqrt (principalRoot d) ^ 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hrho.le 3) (pow_nonneg (Real.sqrt_nonneg _) 3)]
    calc
      principalRoot d ^ 3 =
          (Real.sqrt (principalRoot d) * Real.sqrt (principalRoot d)) ^ 3 := by
            rw [Real.mul_self_sqrt hrho.le]
      _ = Real.sqrt (principalRoot d) ^ 3 * Real.sqrt (principalRoot d) ^ 3 := by ring
  rw [principalJacobiFactor_eq_principalRoot_pow_three d hd, hsqrt_cube]
  change doubleSine 1 (principalRoot d) 1 ^ 3 = Real.sqrt (principalRoot d) ^ 3
  rw [doubleSine_one (principalRoot d) hrho]
lemma principalNormGhostOverlapReal_zero_eq (d : RankOneDimension) :
    principalNormGhostOverlapReal d 0 = -(Real.sqrt (principalJacobiFactor d))⁻¹ := by
  rw [principalNormGhostOverlapReal_zero, doubleSine'_one_principalRoot_pow_three d d.property]
theorem neg_inv_sqrt_principalJacobiFactor_add_inv (d : ℕ) (hd : 3 < d) {x : ℝ}
    (hx : x = -(Real.sqrt (principalJacobiFactor d))⁻¹) :
    x + x⁻¹ = -(((d : ℝ) - 2) * Real.sqrt ((d : ℝ) + 1)) := by
  have hspos : 0 < Real.sqrt (principalJacobiFactor d) :=
    Real.sqrt_pos.mpr (principalJacobiFactor_pos d hd)
  have hsne : Real.sqrt (principalJacobiFactor d) ≠ 0 := ne_of_gt hspos
  rw [hx, inv_neg, inv_inv, ← sqrt_principalJacobiFactor_add_inv d hd]
  ring
theorem principalNormGhostOverlapReal_zero_add_inv (d : RankOneDimension) :
    principalNormGhostOverlapReal d 0 + (principalNormGhostOverlapReal d 0)⁻¹ =
      -(((d : ℝ) - 2) * Real.sqrt ((d : ℝ) + 1)) :=
  neg_inv_sqrt_principalJacobiFactor_add_inv d d.property (principalNormGhostOverlapReal_zero_eq d)
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def principalZ (d : ℕ) (p q : ℤ) : ℝ :=
  ((q : ℝ) * principalRoot d - (p : ℝ)) / (d : ℝ)
def principalN (d : ℕ) (p q : ℤ) : ℤ :=
  p * ((d : ℤ) - 1) - q
def principalAInvIndexPair (d : ℕ) (p q : ℤ) : IntPhaseSpace :=
  (((principalA d)⁻¹ : SL(2, ℤ)) :
    (Matrix (Fin 2) (Fin 2) ℤ)).mulVec ![p, q]
lemma principalAInvIndexPair_eq (d : ℕ) (p q : ℤ) :
    principalAInvIndexPair d p q =
      ![(1 - (d : ℤ)) * p + (d : ℤ) * ((d : ℤ) - 2) * q,
        -(d : ℤ) * ((d : ℤ) - 2) * p +
          ((d : ℤ) - 1) * ((d : ℤ) ^ 2 - 2 * d - 1) * q] := by
  rw [principalAInvIndexPair, Matrix.SpecialLinearGroup.SL2_inv_expl]
  funext i
  fin_cases i <;>
    simp [coe_principalA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
def principalAInvReductionM1 (d : ℕ) (p q : ℤ) : ℤ :=
  -((d : ℤ) - 2) * p + ((d : ℤ) ^ 2 - 3 * d + 1) * q
def principalAInvReductionM2 (d : ℕ) (p q : ℤ) : ℤ :=
  p - ((d : ℤ) - 2) * q
lemma principalAInvIndexPair_eq_reduction (d : ℕ) (p q : ℤ) :
    principalAInvIndexPair d p q =
      ![p - (d : ℤ) * principalAInvReductionM2 d p q,
        q + (d : ℤ) * principalAInvReductionM1 d p q] := by
  rw [principalAInvIndexPair_eq]
  funext i
  fin_cases i <;>
    simp [principalAInvReductionM1, principalAInvReductionM2] <;>
    ring
lemma principalDoubleSineArg_step (d : ℕ) (hd : 3 < d) (a b : ℤ) :
    ((a : ℝ) * principalRoot d - b) / d / principalRoot d + 1 =
      principalDoubleSineArg d b (b * ((d : ℤ) - 1) - a) := by
  have hρ0 : principalRoot d ≠ 0 := ne_of_gt (principalRoot_pos d hd)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [principalDoubleSineArg]
  push_cast
  field_simp
  linear_combination (-(b : ℝ)) * principalRoot_satisfies_quadratic d hd
lemma principalZ_add_one_eq (d : ℕ) (p q : ℤ) :
    principalZ d p q + 1 = principalDoubleSineArg d q p := by
  rw [principalZ, principalDoubleSineArg]
  ring
lemma principalZ_div_principalRoot_add_one_eq (d : ℕ) (hd : 3 < d) (p q : ℤ) :
    principalZ d p q / principalRoot d + 1 = principalDoubleSineArg d p (principalN d p q) := by
  rw [principalZ, principalN]
  exact principalDoubleSineArg_step d hd q p
lemma principalZ_div_principalRoot_sq_add_one_eq (d : ℕ) (hd : 3 < d) (p q : ℤ) :
    principalZ d p q / principalRoot d ^ 2 + 1 =
      principalDoubleSineArg d (principalN d p q)
        (principalN d p q * ((d : ℤ) - 1) - p) := by
  have hstep := principalZ_div_principalRoot_add_one_eq d hd p q
  have harg : principalZ d p q / principalRoot d =
      ((p : ℝ) * principalRoot d - (principalN d p q : ℝ)) / d := by
    rw [principalDoubleSineArg] at hstep
    linarith
  rw [sq, ← div_div, harg]
  exact principalDoubleSineArg_step d hd p (principalN d p q)
lemma nQP_principalA (d : ℕ) (hd : d ≠ 0) (p q : ℤ) :
    nQP ![(p : ℚ) / d, (q : ℚ) / d] (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (q : ℚ) - ((d : ℚ) - 2) * (p : ℚ) := by
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [nQP, coe_principalA]
  simp
  field_simp
  ring
lemma principalN_shift_eq_mul_nQP (d : ℕ) (p q : ℤ) :
    principalN d p q * ((d : ℤ) - 1) - p - q = (d : ℤ) * (((d : ℤ) - 2) * p - q) := by
  rw [principalN]
  ring
lemma principalN_shift_eq_neg_nQP (d : ℕ) (hd : d ≠ 0) (p q : ℤ) :
    ((d : ℤ) - 2) * p - q =
      -nQP ![(p : ℚ) / d, (q : ℚ) / d] (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [nQP_principalA d hd p q]
  push_cast
  ring
def principalReductionJ (d : ℕ) (p q : ℤ) : ℤ := if p + q ≤ (d : ℤ) then 1 else 2
lemma principalThirdIndex_eq_reductionJ (d : ℕ) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    principalThirdIndex d p q = principalReductionJ d p q * (d : ℤ) - (p + q) := by
  unfold principalThirdIndex principalReductionJ
  split_ifs with h
  · have heq : (-p - q : ℤ) = (1 * (d : ℤ) - (p + q)) + (d : ℤ) * (-1) := by ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  · have heq : (-p - q : ℤ) = (2 * (d : ℤ) - (p + q)) + (d : ℤ) * (-2) := by ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
def principalReductionK (d : ℕ) (p q : ℤ) : ℤ := p - principalReductionJ d p q
lemma principalN_sub_principalThirdIndex_eq (d : ℕ) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    principalN d p q - principalThirdIndex d p q = (d : ℤ) * principalReductionK d p q := by
  rw [principalThirdIndex_eq_reductionJ d p q hp0 hp1 hq0 hq1 hne, principalReductionK,
    principalN]
  ring
def principalReductionL (d : ℕ) (p q : ℤ) : ℤ := ((d : ℤ) - 2) * p - q
lemma principalN_shift_eq_mul_reductionL (d : ℕ) (p q : ℤ) :
    principalN d p q * ((d : ℤ) - 1) - p - q = (d : ℤ) * principalReductionL d p q :=
  principalN_shift_eq_mul_nQP d p q
lemma principalZ_div_principalRoot_eq (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    principalZ d p q / principalRoot d =
      (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) -
        (principalReductionK d p q : ℝ) := by
  have h1 := principalZ_div_principalRoot_add_one_eq d hd p q
  have hn : principalN d p q =
      principalThirdIndex d p q + (d : ℤ) * principalReductionK d p q := by
    have := principalN_sub_principalThirdIndex_eq d p q hp0 hp1 hq0 hq1 hne
    omega
  rw [hn, principalDoubleSineArg_snd_add_mul d (by omega) p (principalThirdIndex d p q)
    (principalReductionK d p q)] at h1
  linarith
lemma principalZ_div_principalRoot_sq_eq (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    principalZ d p q / principalRoot d ^ 2 =
      (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) +
        (principalReductionK d p q : ℝ) * principalRoot d - (principalReductionL d p q : ℝ) := by
  have h1 := principalZ_div_principalRoot_sq_add_one_eq d hd p q
  have hn : principalN d p q =
      principalThirdIndex d p q + (d : ℤ) * principalReductionK d p q := by
    have := principalN_sub_principalThirdIndex_eq d p q hp0 hp1 hq0 hq1 hne
    omega
  have hmnp : principalN d p q * ((d : ℤ) - 1) - p =
      q + (d : ℤ) * principalReductionL d p q := by
    have := principalN_shift_eq_mul_reductionL d p q
    omega
  rw [hmnp, hn, principalDoubleSineArg_fst_add_mul d (by omega) (principalThirdIndex d p q)
      (q + (d : ℤ) * principalReductionL d p q) (principalReductionK d p q),
    principalDoubleSineArg_snd_add_mul d (by omega) (principalThirdIndex d p q) q
      (principalReductionL d p q)] at h1
  linarith
end SIC
end
end

section
noncomputable section
open Real Complex
namespace SIC
lemma sigmaSBase_triple_eq_of_canon (d : ℕ) (p q : ℤ) (w1 w2 w3 : ℝ)
    (h3 : w3 + 1 = principalDoubleSineArg d q p)
    (h2 : w2 + 1 = principalDoubleSineArg d p (principalThirdIndex d p q))
    (h1 : w1 + 1 = principalDoubleSineArg d (principalThirdIndex d p q) q) :
    sigmaSBase w3 (principalRoot d) * sigmaSBase w2 (principalRoot d) *
        sigmaSBase w1 (principalRoot d) =
      (-1 : ℂ) ^ principalSignExp d p q * (principalTripleDoubleSine d p q : ℂ) *
        Complex.exp (sfExpArg w1 (principalRoot d) + sfExpArg w2 (principalRoot d) +
          sfExpArg w3 (principalRoot d)) := by
  rw [sigmaSBase_eq_exp_div, sigmaSBase_eq_exp_div, sigmaSBase_eq_exp_div, h1, h2, h3,
    Complex.exp_add, Complex.exp_add, principalTripleDoubleSine]
  push_cast
  have hne1 := (doubleSine_principalDoubleSineArg_pos d q p).ne'
  have hne2 := (doubleSine_principalDoubleSineArg_pos d p (principalThirdIndex d p q)).ne'
  have hne3 := (doubleSine_principalDoubleSineArg_pos d (principalThirdIndex d p q) q).ne'
  have hcast1 : ((doubleSine' (principalDoubleSineArg d q p) (principalRoot d) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hne1
  have hcast2 : ((doubleSine' (principalDoubleSineArg d p (principalThirdIndex d p q))
      (principalRoot d) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne2
  have hcast3 : ((doubleSine' (principalDoubleSineArg d (principalThirdIndex d p q) q)
      (principalRoot d) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne3
  field_simp
  have hsq : ((-1 : ℂ) ^ principalSignExp d p q) ^ 2 = 1 := by
    rw [← zpow_natCast ((-1 : ℂ) ^ principalSignExp d p q) 2, ← zpow_mul]
    exact Even.neg_one_zpow ⟨principalSignExp d p q, by ring⟩
  exact hsq.symm
theorem principal_sigmaAd_eq (d : ℕ) (p q : ℤ) :
    sigmaS (principalZ d p q) (principalRoot d) 0 0 *
        sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
          (-principalReductionK d p q) *
        sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
          (principalReductionK d p q) (-principalReductionL d p q) =
      qPochhammerFin (principalReductionK d p q)
          (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) /
        (qPochhammerFin (principalReductionK d p q)
            ((principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d)
            (-1 / principalRoot d) *
          qPochhammerFin (principalReductionL d p q)
            ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
            (-1 / principalRoot d)) *
      ((-1 : ℂ) ^ principalSignExp d p q * (principalTripleDoubleSine d p q : ℂ) *
        Complex.exp
          (sfExpArg (principalDoubleSineArg d (principalThirdIndex d p q) q - 1)
              (principalRoot d) +
            sfExpArg (principalDoubleSineArg d p (principalThirdIndex d p q) - 1)
              (principalRoot d) +
            sfExpArg (principalZ d p q) (principalRoot d))) := by
  rw [sigmaS_triple_eq, sigmaSBase_triple_eq_of_canon d p q _ _ _
    (principalZ_add_one_eq d p q) (by ring) (by ring)]
  push_cast
  ring
theorem principal_sf_reduction2 (d : ℕ) (hd : 3 < d) (p q : ℤ) :
    (principalRankOneAdmissibleTuple ⟨d, hd⟩).sfPhase (principalA d) ![p, q] *
        (sigmaS (principalZ d p q) (principalRoot d) 0 0 *
          sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
            (-principalReductionK d p q) *
          sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
            (principalReductionK d p q) (-principalReductionL d p q)) /
        qPochhammerFin (-principalReductionL d p q)
          (principalZ d p q / principalJacobiFactor d) (principalRoot d) =
      (principalRankOneAdmissibleTuple ⟨d, hd⟩).sfPhase (principalA d) ![p, q] *
        (qPochhammerFin (principalReductionK d p q)
            (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) /
          (qPochhammerFin (principalReductionK d p q)
              ((principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d)
              (-1 / principalRoot d) *
            qPochhammerFin (principalReductionL d p q)
              ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
              (-1 / principalRoot d)) *
          ((-1 : ℂ) ^ principalSignExp d p q * (principalTripleDoubleSine d p q : ℂ) *
            Complex.exp
              (sfExpArg (principalDoubleSineArg d (principalThirdIndex d p q) q - 1)
                  (principalRoot d) +
                sfExpArg (principalDoubleSineArg d p (principalThirdIndex d p q) - 1)
                  (principalRoot d) +
                sfExpArg (principalZ d p q) (principalRoot d)))) /
        qPochhammerFin (-principalReductionL d p q)
          (principalZ d p q / principalJacobiFactor d) (principalRoot d) := by
  rw [principal_sigmaAd_eq d p q]
lemma qPochhammerFin_principalRoot_neg_inv (d : ℕ) (hd : 3 < d) (n : ℤ) (z : ℂ) :
    qPochhammerFin n z (-1 / principalRoot d : ℝ) = qPochhammerFin n z (principalRoot d) := by
  have h := principalRoot_add_inv d hd
  have hinv : (principalRoot d)⁻¹ = (d : ℝ) - 1 - principalRoot d := by linarith
  have hne1 : (-1 / principalRoot d : ℝ) = principalRoot d + ((-(d : ℤ) + 1 : ℤ) : ℝ) := by
    rw [show (-1 / principalRoot d : ℝ) = -(principalRoot d)⁻¹ from by ring, hinv]
    push_cast; ring
  rw [hne1, Complex.ofReal_add, Complex.ofReal_intCast, qPochhammerFin_tau_add_intCast]
private lemma principalZ_div_principalJacobiFactor_eq (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    (principalZ d p q : ℂ) / (principalJacobiFactor d : ℂ) =
      ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1 : ℝ) : ℂ) /
          (principalRoot d : ℂ) -
        ((principalReductionL d p q : ℤ) : ℂ) / (principalRoot d : ℂ) +
        ((principalReductionK d p q : ℤ) : ℂ) := by
  have hρ0 : principalRoot d ≠ 0 := ne_of_gt (principalRoot_pos d hd)
  have hstep := principalZ_div_principalRoot_sq_eq d hd p q hp0 hp1 hq0 hq1 hne
  have hzdivR : principalZ d p q / principalJacobiFactor d =
      (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d -
        (principalReductionL d p q : ℝ) / principalRoot d +
        (principalReductionK d p q : ℝ) := by
    rw [principalJacobiFactor_eq_principalRoot_pow_three d hd,
      show principalZ d p q / principalRoot d ^ 3 =
        (principalZ d p q / principalRoot d ^ 2) / principalRoot d by
          rw [div_div, ← pow_succ], hstep]
    field_simp
    ring
  exact_mod_cast hzdivR
theorem principal_qPoch_ell_pair_eq_one (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0))
    (hnv : qPochhammerFin (principalReductionL d p q)
        ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
        (principalRoot d) ≠ 0) :
    qPochhammerFin (principalReductionL d p q)
        ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
        (-1 / principalRoot d) *
      qPochhammerFin (-principalReductionL d p q)
        (principalZ d p q / principalJacobiFactor d) (principalRoot d) = 1 := by
  have hρ0 : principalRoot d ≠ 0 := ne_of_gt (principalRoot_pos d hd)
  rw [show ((-1 : ℂ) / (principalRoot d : ℂ)) = ((-1 / principalRoot d : ℝ) : ℂ) from by
    push_cast; ring]
  rw [qPochhammerFin_principalRoot_neg_inv d hd]
  rw [principalZ_div_principalJacobiFactor_eq d hd p q hp0 hp1 hq0 hq1 hne]
  rw [qPochhammerFin_add_intCast (-principalReductionL d p q)
    (((principalDoubleSineArg d (principalThirdIndex d p q) q - 1 : ℝ) : ℂ) /
        (principalRoot d : ℂ) -
      ((principalReductionL d p q : ℤ) : ℂ) / (principalRoot d : ℂ))
    (principalRoot d) (principalReductionK d p q)]
  have hm : principalRoot d + (principalRoot d)⁻¹ = (((d : ℤ) - 1 : ℤ) : ℝ) := by
    push_cast; exact principalRoot_add_inv d hd
  have hkey := qPochhammerFin_mul_neg_div_eq_one
    ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
    (principalRoot d) ((d : ℤ) - 1) (principalReductionL d p q) hρ0 hm (by exact_mod_cast hnv)
  push_cast at hkey ⊢
  linear_combination hkey
lemma principalW2_div_root_eq (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d =
      (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) +
        ((principalReductionJ d p q - principalThirdIndex d p q : ℤ) : ℝ) := by
  have hr := principalThirdIndex_eq_reductionJ d p q hp0 hp1 hq0 hq1 hne
  have hρ0 : principalRoot d ≠ 0 := ne_of_gt (principalRoot_pos d hd)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [principalDoubleSineArg, principalDoubleSineArg, hr]
  push_cast
  field_simp
  linear_combination ((p : ℝ) + q - principalReductionJ d p q * (d : ℝ)) *
    principalRoot_satisfies_quadratic d hd
theorem principal_qPoch_k_pair_eq_one (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0))
    (hnv : qPochhammerFin (principalReductionK d p q)
        (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) ≠ 0) :
    qPochhammerFin (principalReductionK d p q)
        (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) /
      qPochhammerFin (principalReductionK d p q)
        ((principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d)
        (-1 / principalRoot d) = 1 := by
  rw [show ((-1 : ℂ) / (principalRoot d : ℂ)) = ((-1 / principalRoot d : ℝ) : ℂ) from by
    push_cast; ring]
  rw [qPochhammerFin_principalRoot_neg_inv d hd]
  have hshift := principalW2_div_root_eq d hd p q hp0 hp1 hq0 hq1 hne
  have hshiftC : ((principalDoubleSineArg d p (principalThirdIndex d p q) : ℂ) - 1) /
        (principalRoot d : ℂ) =
      ((principalDoubleSineArg d (principalThirdIndex d p q) q : ℂ) - 1) +
        ((principalReductionJ d p q - principalThirdIndex d p q : ℤ) : ℂ) := by
    exact_mod_cast hshift
  rw [hshiftC, qPochhammerFin_add_intCast]
  exact div_self hnv
lemma principal_sfExpArg_triple_eq (d : ℕ) (hd : 3 < d) (p q r : ℤ) :
    sfExpArg (principalDoubleSineArg d r q - 1) (principalRoot d) +
        sfExpArg (principalDoubleSineArg d p r - 1) (principalRoot d) +
        sfExpArg (principalDoubleSineArg d q p - 1) (principalRoot d) =
      π * Complex.I / 12 *
        ((-12 * (d : ℂ) ^ 2 + 3 * (d : ℂ) ^ 3 + 18 * (d : ℂ) * p - 6 * (d : ℂ) ^ 2 * p -
              6 * (p : ℂ) ^ 2 + 6 * (d : ℂ) * p ^ 2 + 18 * (d : ℂ) * q - 6 * (d : ℂ) ^ 2 * q -
              12 * (p : ℂ) * q - 6 * (q : ℂ) ^ 2 + 6 * (d : ℂ) * q ^ 2 + 18 * (d : ℂ) * r -
              6 * (d : ℂ) ^ 2 * r - 12 * (p : ℂ) * r - 12 * (q : ℂ) * r - 6 * (r : ℂ) ^ 2 +
              6 * (d : ℂ) * r ^ 2) /
            (d : ℂ) ^ 2) := by
  have hρ0 : (principalRoot d : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (principalRoot_pos d hd)
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show (d : ℝ) ≠ 0 from
    Nat.cast_ne_zero.mpr (by omega))
  have hquad : (principalRoot d : ℂ) ^ 2 - ((d : ℂ) - 1) * (principalRoot d : ℂ) + 1 = 0 := by
    exact_mod_cast principalRoot_satisfies_quadratic d hd
  simp only [sfExpArg, faddeevSExpArg, principalDoubleSineArg]
  push_cast
  field_simp
  linear_combination
    (3 * (d : ℂ) ^ 2 - 6 * d * p + 6 * p ^ 2 - 6 * d * q + 6 * q ^ 2 - 6 * d * r + 6 * r ^ 2) *
      hquad
theorem principal_phase_triple_exp_eq_one (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    (principalRankOneAdmissibleTuple ⟨d, hd⟩).sfPhase (principalA d) ![p, q] *
        (-1 : ℂ) ^ principalSignExp d p q *
        Complex.exp
          (sfExpArg (principalDoubleSineArg d (principalThirdIndex d p q) q - 1)
              (principalRoot d) +
            sfExpArg (principalDoubleSineArg d p (principalThirdIndex d p q) - 1)
              (principalRoot d) +
            sfExpArg (principalZ d p q) (principalRoot d)) = 1 := by
  have hc : (principalRankOneAdmissibleTuple ⟨d, hd⟩).conductorRatio = 1 :=
    principalRankOneAdmissibleTuple_conductorRatio ⟨d, hd⟩
  rw [RankOneAdmissibleTuple.sfPhase_of_conductorRatio_eq_one _ hc]
  simp only [principalRankOneAdmissibleTuple_d, principalRankOneAdmissibleTuple_Q]
  rw [rademacherInvariant_principalA d hd]
  have hz : principalZ d p q = principalDoubleSineArg d q p - 1 := by
    have := principalZ_add_one_eq d p q; linarith
  rw [hz, principal_sfExpArg_triple_eq d hd p q (principalThirdIndex d p q)]
  have hr := principalThirdIndex_eq_reductionJ d p q hp0 hp1 hq0 hq1 hne
  have hsign : sfSignExp d ![p, q] = (d : ℤ) + (1 + d) * (1 + p) * (1 + q) := by
    simp only [sfSignExp, show (![p, q] : IntPhaseSpace) 0 = p from rfl,
      show (![p, q] : IntPhaseSpace) 1 = q from rfl]
  have heval : (principalOneSICForm d).eval ((![p, q] : IntPhaseSpace) 0)
      ((![p, q] : IntPhaseSpace) 1) = p ^ 2 + (1 - (d : ℤ)) * p * q + q ^ 2 := by
    simp only [BinaryQF.eval, principalOneSICForm,
      show (![p, q] : IntPhaseSpace) 0 = p from rfl, show (![p, q] : IntPhaseSpace) 1 = q from rfl]
    ring
  rw [hsign, heval, displacementPhase_eq_exp]
  have hcast : ((3 * (d : ℚ) - 12 : ℚ) : ℂ) = 3 * (d : ℂ) - 12 := by push_cast; ring
  have hd0 : (d : ℂ) ≠ 0 := by
    exact_mod_cast (show (d : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
  rw [hcast, hr, principalSignExp]
  rw [show (-1 : ℂ) = Complex.exp (π * Complex.I) from Complex.exp_pi_mul_I.symm]
  simp only [← Complex.exp_int_mul]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  by_cases hcase : p + q ≤ (d : ℤ)
  · have hj : principalReductionJ d p q = 1 := ite_eq_left hcase
    rw [hj, min_eq_right hcase]
    obtain ⟨cp, hcp⟩ := Int.even_mul_pred_self p
    obtain ⟨cq, hcq⟩ := Int.even_mul_pred_self q
    have hcpC : (p : ℂ) * (p - 1) = (cp : ℂ) + cp := by exact_mod_cast hcp
    have hcqC : (q : ℂ) * (q - 1) = (cq : ℂ) + cq := by exact_mod_cast hcq
    rw [show (1 : ℂ) = Complex.exp
        (((1 - cp - cq + p * q + (d : ℤ) * (1 + p) * (1 + q) : ℤ) : ℂ) * (2 * π * Complex.I))
        from (Complex.exp_int_mul_two_pi_mul_I _).symm]
    congr 1
    push_cast
    field_simp
    linear_combination (-12 * (d : ℂ) ^ 2) * hcpC + (-12 * (d : ℂ) ^ 2) * hcqC
  · have hlt : (d : ℤ) < p + q := not_le.mp hcase
    have hj : principalReductionJ d p q = 2 := ite_eq_right hcase
    rw [hj, min_eq_left hlt.le]
    obtain ⟨cp, hcp⟩ := Int.even_mul_succ_self p
    obtain ⟨cq, hcq⟩ := Int.even_mul_succ_self q
    have hcpC : (p : ℂ) * (p + 1) = (cp : ℂ) + cp := by exact_mod_cast hcp
    have hcqC : (q : ℂ) * (q + 1) = (cq : ℂ) + cq := by exact_mod_cast hcq
    rw [show (1 : ℂ) = Complex.exp
        (((1 - cp - cq + p * q + (d : ℤ) * (2 + p + q + p * q) : ℤ) : ℂ) * (2 * π * Complex.I))
        from (Complex.exp_int_mul_two_pi_mul_I _).symm]
    congr 1
    push_cast
    field_simp
    linear_combination (-12 * (d : ℂ) ^ 2) * hcpC + (-12 * (d : ℂ) ^ 2) * hcqC
theorem principal_sf_reduction2_eq_one (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0))
    (hnvK : qPochhammerFin (principalReductionK d p q)
        (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) ≠ 0)
    (hnvL : qPochhammerFin (principalReductionL d p q)
        ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
        (principalRoot d) ≠ 0) :
    (principalRankOneAdmissibleTuple ⟨d, hd⟩).sfPhase (principalA d) ![p, q] *
        (sigmaS (principalZ d p q) (principalRoot d) 0 0 *
          sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
            (-principalReductionK d p q) *
          sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
            (principalReductionK d p q) (-principalReductionL d p q)) /
        qPochhammerFin (-principalReductionL d p q)
          (principalZ d p q / principalJacobiFactor d) (principalRoot d) =
      (principalTripleDoubleSine d p q : ℂ) := by
  rw [principal_sf_reduction2 d hd p q]
  have hk := principal_qPoch_k_pair_eq_one d hd p q hp0 hp1 hq0 hq1 hne hnvK
  have hl := principal_qPoch_ell_pair_eq_one d hd p q hp0 hp1 hq0 hq1 hne hnvL
  have hphase := principal_phase_triple_exp_eq_one d hd p q hp0 hp1 hq0 hq1 hne
  have hB0 : qPochhammerFin (principalReductionK d p q)
      ((principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d)
      (-1 / principalRoot d) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hk
    exact one_ne_zero hk.symm
  rw [div_eq_one_iff_eq hB0] at hk
  rw [hk]
  have hC0 : qPochhammerFin (principalReductionL d p q)
      ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
      (-1 / principalRoot d) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hl; exact one_ne_zero hl.symm
  have hF0 : qPochhammerFin (-principalReductionL d p q)
      (principalZ d p q / principalJacobiFactor d) (principalRoot d) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hl; exact one_ne_zero hl.symm
  simp only [neg_div] at hB0 hC0 hl
  field_simp [hB0, hC0, hF0]
  linear_combination
    (-(principalTripleDoubleSine d p q : ℂ)) * hl + (principalTripleDoubleSine d p q : ℂ) * hphase
end SIC
end
end

section
noncomputable section
open Real Complex
namespace SIC
private lemma principal_affine_div_ne_int (d : ℕ) (hd : 3 < d) (a b m : ℤ) (ha : a ≠ 0) :
    ((a : ℝ) * principalRoot d + b) / d ≠ m := by
  have hirr : Irrational (((a : ℝ) * principalRoot d + b) / d) := by
    exact (((principalRoot_irrational d hd).intCast_mul ha).add_intCast b).div_natCast
      (by omega)
  exact hirr.ne_int m
private lemma principalThirdIndex_ne_zero_of_q_eq_zero (d : ℕ) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hne : ¬(p = 0 ∧ q = 0)) (hq : q = 0) :
    principalThirdIndex d p q ≠ 0 := by
  intro hr
  have hdvdnegp : (d : ℤ) ∣ -p := by
    rw [Int.dvd_iff_emod_eq_zero]
    simpa [principalThirdIndex, hq] using hr
  obtain ⟨c, hc⟩ := hdvdnegp
  have hdvdp : (d : ℤ) ∣ p := by
    refine ⟨-c, ?_⟩
    linear_combination -hc
  have hp : p = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hp0 hp1 hdvdp
  exact hne ⟨hp, hq⟩
private lemma principal_k_exponent_eq (d : ℕ) (hd : 3 < d) (p q k : ℤ) :
    principalDoubleSineArg d (principalThirdIndex d p q) q - 1 +
        k * principalRoot d =
      (((principalThirdIndex d p q + d * k : ℤ) : ℝ) * principalRoot d - q) / d := by
  rw [principalDoubleSineArg]
  push_cast
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp
  ring
private lemma principal_ell_exponent_eq (d : ℕ) (hd : 3 < d) (p q k : ℤ) :
    (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d +
        k * principalRoot d =
      (((q + d * k : ℤ) : ℝ) * principalRoot d +
          (principalThirdIndex d p q - q * ((d : ℤ) - 1) : ℤ)) / d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hρ0 : principalRoot d ≠ 0 := (principalRoot_irrational d hd).ne_zero
  have hquad := principalRoot_satisfies_quadratic d hd
  rw [principalDoubleSineArg]
  push_cast
  field_simp
  linear_combination (-(q : ℝ)) * hquad
theorem principal_qPoch_k_ne_zero (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    qPochhammerFin (principalReductionK d p q)
      (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) ≠ 0 := by
  have hz : (principalDoubleSineArg d (principalThirdIndex d p q) q : ℂ) - 1 =
      ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hz]
  let n := principalReductionK d p q
  let z := principalDoubleSineArg d (principalThirdIndex d p q) q - 1
  change qPochhammerFin n z (principalRoot d) ≠ 0
  refine qPochhammerFin_ne_zero_of_forall_ne_int n z (principalRoot d) ?_
  intro k _ m
  dsimp only [z]
  rw [principal_k_exponent_eq d hd]
  by_cases ha : principalThirdIndex d p q + d * k = 0
  · have hq : q ≠ 0 := fun hq => principalThirdIndex_ne_zero_of_q_eq_zero
        d p q hp0 hp1 hne hq (Int.eq_zero_of_dvd_of_nonneg_of_lt
          (Int.emod_nonneg _ (by exact_mod_cast (by omega : d ≠ 0)))
          (Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < d)))
          ⟨-k, by linear_combination ha⟩)
    rw [ha]
    norm_num only [Int.cast_zero, zero_mul, zero_sub]
    exact neg_intCast_div_natCast_ne_int d q m (lt_of_le_of_ne hq0 hq.symm) hq1
  · simpa only [Int.cast_neg, sub_eq_add_neg] using
      principal_affine_div_ne_int d hd _ (-q) m ha
theorem principal_qPoch_ell_ne_zero (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    qPochhammerFin (principalReductionL d p q)
      ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
      (principalRoot d) ≠ 0 := by
  have hz : ((principalDoubleSineArg d (principalThirdIndex d p q) q : ℂ) - 1) /
        (principalRoot d : ℂ) =
      (((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d : ℝ) :
        ℂ) := by push_cast; rfl
  rw [hz]
  let n := principalReductionL d p q
  let z := (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d
  change qPochhammerFin n z (principalRoot d) ≠ 0
  refine qPochhammerFin_ne_zero_of_forall_ne_int n z (principalRoot d) ?_
  intro k _ m
  dsimp only [z]
  rw [principal_ell_exponent_eq d hd]
  by_cases ha : q + d * k = 0
  · have hdvdq : (d : ℤ) ∣ q := ⟨-k, by linear_combination ha⟩
    have hq : q = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hq0 hq1 hdvdq
    subst q
    have hdZ0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hdZpos : (0 : ℤ) < d := by exact_mod_cast (by omega : 0 < d)
    have hr0 := Int.emod_nonneg (-p - 0) hdZ0
    have hr1 := Int.emod_lt_of_pos (-p - 0) hdZpos
    have hrne := principalThirdIndex_ne_zero_of_q_eq_zero d p 0 hp0 hp1 hne rfl
    rw [ha]
    norm_num only [Int.cast_zero, zero_mul, zero_sub, mul_zero, sub_zero]
    intro heq
    norm_num at heq
    have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hr0R : (0 : ℝ) ≤ principalThirdIndex d p 0 := by
      exact_mod_cast (show 0 ≤ principalThirdIndex d p 0 from hr0)
    have hr1R : (principalThirdIndex d p 0 : ℝ) < d := by
      exact_mod_cast (show principalThirdIndex d p 0 < (d : ℤ) from hr1)
    have hlower : (0 : ℝ) < (principalThirdIndex d p 0 : ℝ) / d :=
      div_pos (lt_of_le_of_ne hr0R (Ne.symm (by exact_mod_cast hrne))) hdR
    have hupper : (principalThirdIndex d p 0 : ℝ) / d < 1 := (div_lt_one hdR).2 hr1R
    have hmPos : (0 : ℤ) < m := by exact_mod_cast (heq ▸ hlower)
    have hmLt : m < 1 := by exact_mod_cast (heq ▸ hupper)
    omega
  · exact principal_affine_div_ne_int d hd _
      (principalThirdIndex d p q - q * ((d : ℤ) - 1)) m ha
theorem principal_sf_reduction2_eq_one_unconditional (d : ℕ) (hd : 3 < d)
    (p q : ℤ) (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    (principalRankOneAdmissibleTuple ⟨d, hd⟩).sfPhase (principalA d) ![p, q] *
        (sigmaS (principalZ d p q) (principalRoot d) 0 0 *
          sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
            (-principalReductionK d p q) *
          sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
            (principalReductionK d p q) (-principalReductionL d p q)) /
        qPochhammerFin (-principalReductionL d p q)
          (principalZ d p q / principalJacobiFactor d) (principalRoot d) =
      (principalTripleDoubleSine d p q : ℂ) := by
  exact principal_sf_reduction2_eq_one d hd p q hp0 hp1 hq0 hq1 hne
    (principal_qPoch_k_ne_zero d hd p q hp0 hp1 hq0 hq1 hne)
    (principal_qPoch_ell_ne_zero d hd p q hp0 hp1 hq0 hq1 hne)
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
noncomputable def principalSigmaAdCanonical (d : ℕ) (p q : ℤ) : ℂ :=
  if p = 0 ∧ q = 0 then
    sigmaSBase 0 (principalRoot d) ^ 3
  else
    sigmaS (principalZ d p q) (principalRoot d) 0 0 *
      sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1)
        (principalRoot d) 0 (-principalReductionK d p q) *
      sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1)
        (principalRoot d) (principalReductionK d p q) (-principalReductionL d p q)
noncomputable def principalSFModularCocycleAdCanonical (d : ℕ) (p q : ℤ) : ℂ :=
  principalSigmaAdCanonical d p q /
    qPochhammerFin (-principalReductionL d p q)
      (principalZ d p q / principalJacobiFactor d) (principalRoot d)
theorem sfPhase_mul_principalSFModularCocycleAdCanonical (d : ℕ) (hd : 3 < d)
    (p q : ℤ) (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (hne : ¬(p = 0 ∧ q = 0)) :
    (principalRankOneAdmissibleTuple ⟨d, hd⟩).sfPhase (principalA d) ![p, q] *
        principalSFModularCocycleAdCanonical d p q =
      (principalTripleDoubleSine d p q : ℂ) := by
  rw [principalSFModularCocycleAdCanonical, principalSigmaAdCanonical, ite_eq_right hne]
  simpa only [mul_div_assoc] using
    principal_sf_reduction2_eq_one_unconditional d hd p q hp0 hp1 hq0 hq1 hne
theorem sfPhase_mul_principalSFModularCocycleAdCanonical_zero
    (d : RankOneDimension) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0 : IntPhaseSpace) *
        principalSFModularCocycleAdCanonical d 0 0 =
      principalNormGhostOverlap d (0 : IntPhaseSpace) := by
  rw [principalSFModularCocycleAdCanonical, principalSigmaAdCanonical, ite_eq_left ⟨rfl, rfl⟩]
  simpa [principalReductionL, qPochhammerFin] using
    sfPhase_zero_mul_sigmaSBase_zero_cube d
noncomputable def principalSFModularCocycleAd (d : ℕ) (p : IntPhaseSpace) : ℂ :=
  principalSFModularCocycleAdCanonical d (canonicalIntPhaseSpaceRep d p 0)
    (canonicalIntPhaseSpaceRep d p 1)
theorem principalSFModularCocycleAd_eq_canonical (d : ℕ) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ)) :
    principalSFModularCocycleAd d ![p, q] = principalSFModularCocycleAdCanonical d p q := by
  rw [principalSFModularCocycleAd]
  congr 1 <;>
    simp [canonicalIntPhaseSpaceRep, Int.emod_eq_of_lt hp0 hp1, Int.emod_eq_of_lt hq0 hq1]
theorem principalSFModularCocycleAd_eq_of_modEq (d : ℕ) (p p' : IntPhaseSpace)
    (hmod : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    principalSFModularCocycleAd d p' = principalSFModularCocycleAd d p := by
  have hcan := canonicalIntPhaseSpaceRep_eq_of_mod_eq d hmod
  rw [principalSFModularCocycleAd, principalSFModularCocycleAd, hcan]
theorem principalSFModularCocycleAdCanonical_ne_zero (d : RankOneDimension) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ)) :
    principalSFModularCocycleAdCanonical d p q ≠ 0 := by
  by_cases hzero : p = 0 ∧ q = 0
  · rw [hzero.1, hzero.2]
    intro h
    have horigin := sfPhase_mul_principalSFModularCocycleAdCanonical_zero d
    rw [h, mul_zero] at horigin
    exact principalNormGhostOverlap_ne_zero d 0 horigin.symm
  · intro h
    have hnonzero := sfPhase_mul_principalSFModularCocycleAdCanonical
      d d.property p q hp0 hp1 hq0 hq1 hzero
    rw [h, mul_zero] at hnonzero
    exact (Complex.ofReal_ne_zero.mpr (principalTripleDoubleSine_ne_zero d p q)) hnonzero.symm
theorem principalSFModularCocycleAd_ne_zero (d : RankOneDimension)
    (p : IntPhaseSpace) : principalSFModularCocycleAd d p ≠ 0 :=
  principalSFModularCocycleAdCanonical_ne_zero d _ _
    (canonicalIntPhaseSpaceRep_nonneg (by omega) p 0) (canonicalIntPhaseSpaceRep_lt (by omega) p 0)
    (canonicalIntPhaseSpaceRep_nonneg (by omega) p 1) (canonicalIntPhaseSpaceRep_lt (by omega) p 1)
noncomputable def principalSFModularCocycleAdInv (d : ℕ) (p : IntPhaseSpace) : ℂ :=
  (principalSFModularCocycleAd d (principalAInvIndexPair d (p 0) (p 1)))⁻¹
lemma canonicalIntPhaseSpaceRep_principalAInvIndexPair_eq (d : ℕ) (p q : ℤ) :
    canonicalIntPhaseSpaceRep d (principalAInvIndexPair d p q) =
      canonicalIntPhaseSpaceRep d ![p, q] := by
  rw [principalAInvIndexPair_eq_reduction]
  funext i
  fin_cases i
  · change (p - (d : ℤ) * principalAInvReductionM2 d p q) % (d : ℤ) = p % (d : ℤ)
    rw [show p - (d : ℤ) * principalAInvReductionM2 d p q =
        p + (d : ℤ) * (-principalAInvReductionM2 d p q) by ring,
      Int.add_mul_emod_self_left]
  · change (q + (d : ℤ) * principalAInvReductionM1 d p q) % (d : ℤ) = q % (d : ℤ)
    rw [Int.add_mul_emod_self_left]
theorem principalSFModularCocycleAdInv_eq_inv (d : ℕ) (p : IntPhaseSpace) :
    principalSFModularCocycleAdInv d p = (principalSFModularCocycleAd d p)⁻¹ := by
  have hp : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> rfl
  have hcan := canonicalIntPhaseSpaceRep_principalAInvIndexPair_eq d (p 0) (p 1)
  rw [hp] at hcan
  unfold principalSFModularCocycleAdInv principalSFModularCocycleAd
  rw [hcan]
theorem principalSFModularCocycleAdInv_mul_self (d : RankOneDimension)
    (p : IntPhaseSpace) :
    principalSFModularCocycleAdInv d p * principalSFModularCocycleAd d p = 1 := by
  rw [principalSFModularCocycleAdInv_eq_inv]
  exact inv_mul_cancel₀ (principalSFModularCocycleAd_ne_zero d p)
theorem principalSFModularCocycleAdInv_eq_of_modEq (d : ℕ) (p p' : IntPhaseSpace)
    (hmod : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    principalSFModularCocycleAdInv d p' = principalSFModularCocycleAdInv d p := by
  rw [principalSFModularCocycleAdInv_eq_inv, principalSFModularCocycleAdInv_eq_inv,
    principalSFModularCocycleAd_eq_of_modEq d p p' hmod]
noncomputable def principalRealShiftConvolutionSum (d : ℕ) (lam : ℤ) [NeZero d]
    (I : PhaseSpaceTransversal d) (p : IntPhaseSpace) : ℂ :=
  ∑ c : PhaseSpaceMod d,
    (standardRoot d) ^ intSymplecticForm p
        (shiftZaunerAction lam (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr c)) *
      principalSFModularCocycleAd d (I.repr c) *
      principalSFModularCocycleAdInv d (I.repr c - p)
def IsPrincipalRealShift (d : RankOneDimension) (lam : ℤ) : Prop :=
  (principalRankOneAdmissibleTuple d).IsShiftCoprime lam ∧
    ∀ (p : IntPhaseSpace) (I : PhaseSpaceTransversal d),
      I.repr 0 = 0 → I.repr (intPhaseSpaceMod d p) = p →
      principalRealShiftConvolutionSum d lam I p =
        if intPhaseSpaceMod d p = 0 then (d : ℂ) ^ 2 else 0
private lemma dvd_intSymplecticForm_shiftZaunerAction_sub (d : ℕ) (lam : ℤ)
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) {p p' q q' : IntPhaseSpace}
    (hp : intPhaseSpaceMod d p' = intPhaseSpaceMod d p)
    (hq : intPhaseSpaceMod d q' = intPhaseSpaceMod d q) :
    (d : ℤ) ∣ intSymplecticForm p' (shiftZaunerAction lam M q') -
      intSymplecticForm p (shiftZaunerAction lam M q) := by
  obtain ⟨a, ha⟩ := exists_eq_add_smul_of_intPhaseSpaceMod_eq d hp
  obtain ⟨b, hb⟩ := exists_eq_add_smul_of_intPhaseSpaceMod_eq d hq
  set Y := (lam • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) + M).mulVec b with hY
  have hact : shiftZaunerAction lam M q' = shiftZaunerAction lam M q + (d : ℤ) • Y := by
    rw [hb]
    unfold shiftZaunerAction
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  refine ⟨intSymplecticForm p Y + intSymplecticForm a (shiftZaunerAction lam M q) +
    (d : ℤ) * intSymplecticForm a Y, ?_⟩
  rw [ha, hact, intSymplecticForm_add_smul_left, intSymplecticForm_add_smul,
    intSymplecticForm_add_smul]
  ring
theorem principalRealShiftConvolutionSum_eq_of_modEq (d : ℕ) (lam : ℤ) [NeZero d]
    (I I' : PhaseSpaceTransversal d) {p p' : IntPhaseSpace}
    (hp : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    principalRealShiftConvolutionSum d lam I' p' =
      principalRealShiftConvolutionSum d lam I p := by
  unfold principalRealShiftConvolutionSum
  refine Finset.sum_congr rfl fun c _ => ?_
  have hq : intPhaseSpaceMod d (I'.repr c) = intPhaseSpaceMod d (I.repr c) := by
    rw [I.residue_repr, I'.residue_repr]
  have hdiff : intPhaseSpaceMod d (I'.repr c - p') = intPhaseSpaceMod d (I.repr c - p) := by
    funext i
    have h1 := congrFun hq i
    have h2 := congrFun hp i
    simpa [intPhaseSpaceMod] using congrArg₂ (· - ·) h1 h2
  rw [principalSFModularCocycleAd_eq_of_modEq d (I.repr c) (I'.repr c) hq,
    principalSFModularCocycleAdInv_eq_of_modEq d (I.repr c - p) (I'.repr c - p') hdiff,
    standardRoot_zpow_eq_of_dvd_sub
      (dvd_intSymplecticForm_shiftZaunerAction_sub d lam _ hp hq)]
def PrincipalRealShiftTCC : Prop :=
  ∀ d : RankOneDimension, IsPrincipalRealShift d 1
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma principalZ_eq_principalDoubleSineArg_sub_one (d : ℕ) (p q : ℤ) :
    principalZ d p q = principalDoubleSineArg d q p - 1 := by
  rw [principalZ, principalDoubleSineArg]; ring
lemma principalDoubleSineArg_sub_one_mem_Ioo (d : ℕ) (hd : 3 < d) (u v : ℤ)
    (hu : 0 ≤ u) (hu' : u < (d : ℤ)) (hv : 0 ≤ v) (hv' : v < (d : ℤ)) :
    -1 < principalDoubleSineArg d u v - 1 ∧
      principalDoubleSineArg d u v - 1 < principalRoot d := by
  obtain ⟨h1, h2⟩ := principalDoubleSineArg_mem_Ioo d hd u v hu hu' hv hv'
  exact ⟨by linarith, by linarith⟩
lemma principalDoubleSineArg_sub_one_latticeFree (d : ℕ) (hd : 3 < d) (u v : ℤ)
    (hu : 0 ≤ u) (hu' : u < (d : ℤ)) (hv : 0 ≤ v) (hv' : v < (d : ℤ)) (hne : ¬(u = 0 ∧ v = 0)) :
    SigmaSLatticeFree (principalRoot d) (principalDoubleSineArg d u v - 1) := by
  have hd0 : ((d : ℝ)) ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < (d : ℝ))
  have hirr := principalRoot_irrational d hd
  intro a b hab
  rw [principalDoubleSineArg] at hab
  have hkey : (((u - a * d : ℤ)) : ℝ) * principalRoot d = (((v + b * d : ℤ)) : ℝ) := by
    have hd0' : (0 : ℝ) < (d : ℝ) := by positivity
    push_cast
    field_simp at hab
    linarith
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
  have hu_eq : u - a * d = 0 := by
    by_contra hzero
    exact Irrational.ne_int (Irrational.intCast_mul hirr hzero) (v + b * d) hkey
  have hv_eq : v + b * d = 0 := by
    have h0 : ((0 : ℤ) : ℝ) * principalRoot d = (((v + b * d : ℤ)) : ℝ) := by
      rw [← hu_eq]; exact hkey
    exact_mod_cast (by simpa using h0.symm : ((v + b * d : ℤ) : ℝ) = ((0 : ℤ) : ℝ))
  exact hne ⟨Int.eq_zero_of_dvd_of_nonneg_of_lt hu hu' ⟨a, by linear_combination hu_eq⟩,
    Int.eq_zero_of_dvd_of_nonneg_of_lt hv hv' ⟨-b, by linear_combination hv_eq⟩⟩
lemma principalThirdIndex_mem (d : ℕ) (hd : 3 < d) (p q : ℤ) :
    0 ≤ principalThirdIndex d p q ∧ principalThirdIndex d p q < (d : ℤ) := by
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
  exact ⟨Int.emod_nonneg _ hdpos.ne', Int.emod_lt_of_pos _ hdpos⟩
private lemma principalThirdIndex_ne_zero_of_fst (d : ℕ) (p q : ℤ)
    (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ)) (hne : ¬(p = 0 ∧ q = 0)) :
    ¬(p = 0 ∧ principalThirdIndex d p q = 0) := by
  rintro ⟨hp, hr⟩
  refine hne ⟨hp, ?_⟩
  rw [principalThirdIndex, hp] at hr
  have hdvd : (d : ℤ) ∣ q := (dvd_neg.mp (by simpa using Int.dvd_of_emod_eq_zero hr))
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt hq0 hq1 hdvd
private lemma principalThirdIndex_ne_zero_of_snd (d : ℕ) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hne : ¬(p = 0 ∧ q = 0)) :
    ¬(principalThirdIndex d p q = 0 ∧ q = 0) := by
  rintro ⟨hr, hq⟩
  refine hne ⟨?_, hq⟩
  rw [principalThirdIndex, hq] at hr
  have hdvd : (d : ℤ) ∣ p := (dvd_neg.mp (by simpa using Int.dvd_of_emod_eq_zero hr))
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt hp0 hp1 hdvd
theorem wordSigmaS_principalA_eq_triple (d : ℕ) (hd : 3 < d) (z : ℝ)
    (h0 : 0 ≤ (principalA d) 1 0) :
    wordSigmaS z (principalRoot d) (principalA d) h0 =
      sigmaSHonest (z / principalRoot d ^ 2) (principalRoot d) *
        sigmaSHonest (z / principalRoot d) (principalRoot d) *
        sigmaSHonest z (principalRoot d) := by
  have hd4 : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have hAlow : (principalA d) 1 0 = (d : ℤ) * ((d : ℤ) - 2) := by simp [coe_principalA]
  have hAne : (principalA d) 1 0 ≠ 0 := by rw [hAlow]; nlinarith
  have hU2low := principalU_sq_lowerLeft d
  have hU2ne : (principalU d ^ 2 : SL(2, ℤ)) 1 0 ≠ 0 := by rw [hU2low]; omega
  have h0U2 : 0 ≤ (principalU d ^ 2 : SL(2, ℤ)) 1 0 := by rw [hU2low]; omega
  have hUlow := principalU_lowerLeft d
  have hUne : (principalU d : SL(2, ℤ)) 1 0 ≠ 0 := by rw [hUlow]; omega
  have h0U : 0 ≤ (principalU d : SL(2, ℤ)) 1 0 := by rw [hUlow]; omega
  have hIlow : ((1 : SL(2, ℤ))) 1 0 = 0 := by simp
  have h0I : 0 ≤ ((1 : SL(2, ℤ))) 1 0 := by rw [hIlow]
  rw [wordSigmaS_step _ _ h0 hAne (hjStep_snd_principalA d hd) h0U2,
    wordSigmaS_step _ _ h0U2 hU2ne (hjStep_snd_principalU_sq d hd) h0U,
    wordSigmaS_step _ _ h0U hUne (hjStep_snd_principalU d hd) h0I,
    wordSigmaS_of_lowerLeft_eq_zero _ _ _ h0I hIlow,
    fltDenominator_principalU_sq_principalRoot d hd,
    flt_principalU_sq_principalRoot d hd,
    fltDenominator_principalU_principalRoot d,
    flt_principalU_principalRoot d hd, Matrix.SpecialLinearGroup.coe_one,
    fltDenominator_one, flt_one, div_one]
  ring
theorem wordSigmaS_principalA (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ))
    (h0 : 0 ≤ (principalA d) 1 0) :
    wordSigmaS (principalZ d p q) (principalRoot d) (principalA d) h0 =
      principalSigmaAdCanonical d p q := by
  rw [wordSigmaS_principalA_eq_triple d hd, principalSigmaAdCanonical]
  by_cases hne : p = 0 ∧ q = 0
  ·
    rw [ite_eq_left hne]
    obtain ⟨hp, hq⟩ := hne
    subst hp
    subst hq
    rw [show principalZ d 0 0 = 0 by simp [principalZ], zero_div, zero_div, sigmaSHonest_zero]
    ring
  rw [ite_eq_right hne]
  have hρpos := principalRoot_pos d hd
  obtain ⟨hr0, hr1⟩ := principalThirdIndex_mem d hd p q
  have hfac3 : sigmaSHonest (principalZ d p q) (principalRoot d) =
      sigmaS (principalZ d p q) (principalRoot d) 0 0 := by
    have hshape := principalZ_eq_principalDoubleSineArg_sub_one d p q
    obtain ⟨hb1, hb2⟩ := principalDoubleSineArg_sub_one_mem_Ioo d hd q p hq0 hq1 hp0 hp1
    refine sigmaSHonest_eq_sigmaS _ _ _ 0 0 hρpos (by rw [hshape]; exact hb1)
      (by rw [hshape]; exact hb2) ?_ (by push_cast; ring)
    rw [hshape]
    exact principalDoubleSineArg_sub_one_latticeFree d hd q p hq0 hq1 hp0 hp1
      (fun h => hne ⟨h.2, h.1⟩)
  have hfac2 : sigmaSHonest (principalZ d p q / principalRoot d) (principalRoot d) =
      sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
        (-principalReductionK d p q) := by
    obtain ⟨hb1, hb2⟩ :=
      principalDoubleSineArg_sub_one_mem_Ioo d hd p (principalThirdIndex d p q) hp0 hp1 hr0 hr1
    refine sigmaSHonest_eq_sigmaS _ _ _ 0 _ hρpos hb1 hb2
      (principalDoubleSineArg_sub_one_latticeFree d hd p (principalThirdIndex d p q) hp0 hp1 hr0 hr1
        (principalThirdIndex_ne_zero_of_fst d p q hq0 hq1 hne)) ?_
    rw [principalZ_div_principalRoot_eq d hd p q hp0 hp1 hq0 hq1 hne]
    push_cast
    ring
  have hfac1 : sigmaSHonest (principalZ d p q / principalRoot d ^ 2) (principalRoot d) =
      sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
        (principalReductionK d p q) (-principalReductionL d p q) := by
    obtain ⟨hb1, hb2⟩ :=
      principalDoubleSineArg_sub_one_mem_Ioo d hd (principalThirdIndex d p q) q hr0 hr1 hq0 hq1
    refine sigmaSHonest_eq_sigmaS _ _ _ _ _ hρpos hb1 hb2
      (principalDoubleSineArg_sub_one_latticeFree d hd (principalThirdIndex d p q) q hr0 hr1 hq0 hq1
        (principalThirdIndex_ne_zero_of_snd d p q hp0 hp1 hne)) ?_
    rw [principalZ_div_principalRoot_sq_eq d hd p q hp0 hp1 hq0 hq1 hne]
    push_cast
    ring
  rw [hfac1, hfac2, hfac3]
  ring
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma fracSymplecticFormRat_principalRoot (d : ℕ) (hd : 3 < d) (p q : ℤ) :
    fracSymplecticFormRat ![(p : ℚ) / d, (q : ℚ) / d] (principalRoot d) =
      principalZ d p q := by
  have hd0 : ((d : ℝ)) ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < (d : ℝ))
  rw [fracSymplecticFormRat, principalZ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast]
  field_simp
lemma principalA_mem_gammaSubgroup (d : ℕ) (hd : 3 < d) (p q : ℤ) :
    principalA d ∈ gammaSubgroup ![(p : ℚ) / d, (q : ℚ) / d] := by
  have hd0 : ((d : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine mem_gammaSubgroup_of_mem_Gamma (principalA_mem_Gamma d) (fun i => ?_)
  fin_cases i
  · exact ⟨p, by simp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp⟩
  · exact ⟨q, by simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp⟩
lemma principalA_mem_gammaSubgroup_shiftRationalPoint (d : ℕ) (hd : 3 < d)
    (p : IntPhaseSpace) : principalA d ∈ gammaSubgroup (shiftRationalPoint d p) := by
  simpa [shiftRationalPoint_eq_cons] using principalA_mem_gammaSubgroup d hd (p 0) (p 1)
lemma intCast_neg_principalReductionL_eq_nQP (d : ℕ) (hd : 3 < d) (p q : ℤ) :
    ((-principalReductionL d p q : ℤ) : ℚ) =
      nQP ![(p : ℚ) / d, (q : ℚ) / d] (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have h := principalN_shift_eq_neg_nQP d (by omega) p q
  push_cast at h ⊢
  rw [principalReductionL]
  push_cast
  linarith
theorem sfModularCocycleReal_principalA (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hp0 : 0 ≤ p) (hp1 : p < (d : ℤ)) (hq0 : 0 ≤ q) (hq1 : q < (d : ℤ)) :
    sfModularCocycleReal ![(p : ℚ) / d, (q : ℚ) / d] (principalA d)
        (principalA_mem_gammaSubgroup d hd p q) (principalA_lowerLeft_nonneg d hd)
        (principalRoot d) =
      principalSFModularCocycleAdCanonical d p q := by
  by_cases hzero : p = 0 ∧ q = 0
  · rcases hzero with ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_div,
      show ![(0 : ℚ), (0 : ℚ)] = 0 by ext i; fin_cases i <;> simp,
      sfModularCocycleReal_zero]
    simpa [principalZ, principalSFModularCocycleAdCanonical, principalReductionL,
      qPochhammerFin] using
      wordSigmaS_principalA d hd 0 0 hp0 hp1 hq0 hq1 (principalA_lowerLeft_nonneg d hd)
  have hres : intPhaseSpaceMod d ![p, q] ≠ 0 := by
    intro hz
    obtain ⟨hp, hq⟩ := (intPhaseSpaceMod_eq_zero_iff_dvd d ![p, q]).mp hz
    exact hzero ⟨Int.eq_zero_of_dvd_of_nonneg_of_lt hp0 hp1 hp,
      Int.eq_zero_of_dvd_of_nonneg_of_lt hq0 hq1 hq⟩
  have hr : ¬ IsIntegralIndex ![(p : ℚ) / d, (q : ℚ) / d] := by
    simpa [shiftRationalPoint_eq_cons] using
      not_isIntegralIndex_shiftRationalPoint d (by omega) hres
  rw [sfModularCocycleReal_eq_of_nQP hr _ _ _
      (intCast_neg_principalReductionL_eq_nQP d hd p q),
    fracSymplecticFormRat_principalRoot d hd p q,
    fltDenominator_principalA_principalRoot d, flt_principalA_principalRoot d hd,
    wordSigmaS_principalA d hd p q hp0 hp1 hq0 hq1, principalSFModularCocycleAdCanonical]
lemma ofReal_principalRoot_mem_sfDomain (d : ℕ) (hd : 3 < d) :
    ((principalRoot d : ℝ) : ℂ) ∈ sfDomain ((principalA d) : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [mem_sfDomain_ofReal_iff, fltDenominator_principalA_principalRoot]
  exact principalJacobiFactor_pos d hd
theorem sfModularCocycleReal_principalA_intIndex (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hne : ¬((d : ℤ) ∣ p ∧ (d : ℤ) ∣ q)) :
    sfModularCocycleReal ![(p : ℚ) / d, (q : ℚ) / d] (principalA d)
        (principalA_mem_gammaSubgroup d hd p q) (principalA_lowerLeft_nonneg d hd)
        (principalRoot d) =
      principalSFModularCocycleAd d ![p, q] := by
  have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
  have hdQ : ((d : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd0
    exact this.ne'
  have hp0 : 0 ≤ p % (d : ℤ) := Int.emod_nonneg _ hd0.ne'
  have hp1 : p % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hd0
  have hq0 : 0 ≤ q % (d : ℤ) := Int.emod_nonneg _ hd0.ne'
  have hq1 : q % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hd0
  have hne' : ¬((d : ℤ) ∣ p % (d : ℤ) ∧ (d : ℤ) ∣ q % (d : ℤ)) := by
    rintro ⟨h1, h2⟩
    refine hne ⟨?_, ?_⟩
    · exact Int.mul_ediv_add_emod p (d : ℤ) ▸ dvd_add (Dvd.intro _ rfl) h1
    · exact Int.mul_ediv_add_emod q (d : ℤ) ▸ dvd_add (Dvd.intro _ rfl) h2
  have hcan : principalSFModularCocycleAd d ![p, q] =
      principalSFModularCocycleAdCanonical d (p % (d : ℤ)) (q % (d : ℤ)) := by
    rfl
  have hres_ne : intPhaseSpaceMod d ![p % (d : ℤ), q % (d : ℤ)] ≠ 0 := by
    intro hzero
    exact hne' ((intPhaseSpaceMod_eq_zero_iff_dvd d _).mp hzero)
  have hnonint :
      ¬ IsIntegralIndex ![((p % (d : ℤ) : ℤ) : ℚ) / d, ((q % (d : ℤ) : ℤ) : ℚ) / d] := by
    simpa [shiftRationalPoint_eq_cons] using
      not_isIntegralIndex_shiftRationalPoint d (by omega) hres_ne
  have hmod : intPhaseSpaceMod d ![p, q] =
      intPhaseSpaceMod d ![p % (d : ℤ), q % (d : ℤ)] := by
    funext i
    fin_cases i <;> simp [intPhaseSpaceMod]
  rw [hcan, ← sfModularCocycleReal_principalA d hd (p % (d : ℤ)) (q % (d : ℤ)) hp0 hp1 hq0 hq1]
  refine sfModularCocycleReal_congr_of_sub_intVec _ _ _ _ _ _ (principalRoot_irrational d hd)
    hnonint (ofReal_principalRoot_mem_sfDomain d hd)
    (flt_principalA_principalRoot d hd) ?_
  simpa [shiftRationalPoint_eq_cons] using
    exists_intCast_shiftRationalPoint_sub_of_mod_eq d (by omega) hmod
theorem sfModularCocycleReal'_principalA (d : ℕ) (hd : 3 < d) (p q : ℤ)
    (hq : (p = 0 ∧ q = 0) ∨ ¬((d : ℤ) ∣ p ∧ (d : ℤ) ∣ q)) :
    sfModularCocycleReal' ![(p : ℚ) / d, (q : ℚ) / d] (principalA d) (principalRoot d) =
      principalSFModularCocycleAd d ![p, q] := by
  rw [sfModularCocycleReal'_of_mem (principalA_mem_gammaSubgroup d hd p q),
    sfModularCocycleRealTotal_of_nonneg _ (principalA_lowerLeft_nonneg d hd)]
  rcases hq with ⟨hp, hq⟩ | hne
  · subst hp
    subst hq
    rw [sfModularCocycleReal_principalA d hd 0 0 le_rfl (by omega) le_rfl (by omega),
      principalSFModularCocycleAd_eq_canonical d 0 0 le_rfl (by omega) le_rfl (by omega)]
  · exact sfModularCocycleReal_principalA_intIndex d hd p q hne
end SIC
end
end

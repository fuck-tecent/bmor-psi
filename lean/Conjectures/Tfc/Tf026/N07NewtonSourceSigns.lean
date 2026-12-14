import Conjectures.Tfc.Tf026.N07NewtonPrimitive
import Conjectures.Tfc.Tf026.N07NewtonScalarSigns
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual K' and Phi for the original Newton source

F027 / G3.1--G3.2. The normalized actual primitive and actual inverse reaction
pay the rational K' formula. The already proved rational sign lemmas then
apply to the literal source ratio, with the original strict parameters.
No actual Y/J positivity or shooting comparison is assumed or asserted.
-/

noncomputable section

open Set
open scoped Topology

namespace TfcTf000.NewtonSourceSigns

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonPohozaev TfcTf000.NewtonScalarSigns

def sourcePhi (params : Parameters) (t : ℝ) : ℝ :=
  deriv (sourceRatio params) t - ((params.N : ℝ) - 2) / (2 * (params.N : ℝ))

def sourceCrossingLevel (params : Parameters) : ℝ :=
  boundaryNonlinearity params.p params.q
    ((crossingThreshold (params.N : ℝ) params.p params.q) ^ (params.q - 2)⁻¹)

private theorem newton_parameter_bounds {params : Parameters}
    (hp : params.IsAdmissible) (ha : params.alpha = 2) :
    (params.N : ℝ) + 2 < (params.N : ℝ) * params.p ∧
      2 * (params.N : ℝ) * params.p < ((params.N : ℝ) + 2) * params.q := by
  have hlow := (div_lt_iff₀ hp.N_pos_real).mp hp.2.2.2.1
  have hupp := (div_lt_iff₀ hp.N_add_alpha_pos).mp hp.2.2.2.2
  rw [ha] at hlow hupp
  constructor <;> nlinarith

/-- The rational denominator is positive because it is the factor of the
already proved positive derivative of the ACTUAL inverse branch. -/
theorem sourceAmplitude_denominator_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < (2 - params.p) + (params.q - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := hs.2.2.1
  rw [(hasDerivAt_boundaryNonlinearity (p := params.p) (q := params.q) hs.1).deriv] at hd
  simpa only [neg_sub] using
    pos_of_mul_pos_right hd (Real.rpow_pos_of_pos hs.1 (1 - params.p)).le

private theorem ratio_coefficient_eq_kPrime {p q s : ℝ} (hs : 0 < s) (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * s ^ (q - 2) ≠ 0) :
    1 - amplitudePrimitive p q s * (p * s ^ (p - 1) /
      deriv (boundaryNonlinearity p q) s) / (s ^ p) ^ 2 =
      kPrime p q (s ^ (q - 2)) := by
  have hqpow : s ^ q = s ^ (2 : ℕ) * s ^ (q - 2) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]
    congr 1
    ring
  have hscale : s ^ (2 : ℕ) * s ^ (p - 1) = (s ^ p) ^ 2 * s ^ (1 - p) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul_natCast hs.le p 2,
      ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    ring
  have hnum : amplitudePrimitive p q s * (p * s ^ (p - 1)) =
      p * ((2 - p) / 2 + (q - p) / q * s ^ (q - 2)) * (s ^ p) ^ 2 * s ^ (1 - p) := by
    rw [amplitudePrimitive, hqpow]
    calc
      _ = p * ((2 - p) / 2 + (q - p) / q * s ^ (q - 2)) *
          (s ^ (2 : ℕ) * s ^ (p - 1)) := by ring
      _ = _ := by rw [hscale]; ring
  have hc : amplitudePrimitive p q s *
        (p * s ^ (p - 1) / (s ^ (1 - p) * ((2 - p) + (q - p) * s ^ (q - 2)))) /
        (s ^ p) ^ 2 =
      p * ((2 - p) / 2 + (q - p) / q * s ^ (q - 2)) /
        ((2 - p) + (q - p) * s ^ (q - 2)) := by
    rw [← mul_div_assoc, div_div, hnum]
    field_simp [hq, hden, (Real.rpow_pos_of_pos hs p).ne',
      (Real.rpow_pos_of_pos hs (1 - p)).ne'] <;> ring
  rw [(hasDerivAt_boundaryNonlinearity (p := p) (q := q) hs).deriv]
  simp only [neg_sub]
  rw [hc]
  unfold kPrime
  field_simp [hq, hden] <;> ring

/-- G3.1 is a derivative of the literal normalized H/F, not a formal symbol. -/
theorem sourceRatio_deriv_eq_kPrime {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    deriv (sourceRatio params) t =
      kPrime params.p params.q ((sourceAmplitude params t) ^ (params.q - 2)) := by
  rw [(sourceRatio_hasDerivAt hp ht).deriv,
    (sourceReaction_hasDerivAt hp ht).deriv, sourceReaction_eq_amplitude_power]
  change 1 - amplitudePrimitive params.p params.q (sourceAmplitude params t) *
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) /
        ((sourceAmplitude params t) ^ params.p) ^ 2 = _
  exact ratio_coefficient_eq_kPrime (sourceAmplitude_branch_properties hp ht).1 hp.q_pos.ne'
    (sourceAmplitude_denominator_pos hp ht).ne'

/-- The actual compact Phi is positive at every original interior level. -/
theorem sourcePhi_compact_pos {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : 2 ≤ params.p)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourcePhi params t := by
  rw [sourcePhi, sourceRatio_deriv_eq_kPrime hp ht]
  exact sub_pos.mpr (kPrime_compact_strict_sign hp.N_pos_real hp2 hp.q_gt_p
    (newton_parameter_bounds hp ha).2 (sourceAmplitude_denominator_pos hp ht))

/-- The literal power threshold is positive under the unchanged Newton
strict lower and upper parameter inequalities. -/
theorem sourceCrossingThreshold_pos {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2) :
    0 < crossingThreshold (params.N : ℝ) params.p params.q :=
  crossingThreshold_pos hp.N_pos_real hp2 hp.q_pos hp.q_gt_p
    (newton_parameter_bounds hp ha).1 (newton_parameter_bounds hp ha).2

private theorem crossing_power_and_order {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    ((crossingThreshold (params.N : ℝ) params.p params.q <
        (sourceAmplitude params t) ^ (params.q - 2)) ↔ sourceCrossingLevel params < t) ∧
      (((sourceAmplitude params t) ^ (params.q - 2) <
        crossingThreshold (params.N : ℝ) params.p params.q) ↔ t < sourceCrossingLevel params) := by
  have hc := sourceCrossingThreshold_pos hp ha hp2
  have hs := sourceAmplitude_branch_properties hp ht
  let z := (crossingThreshold (params.N : ℝ) params.p params.q) ^ (params.q - 2)⁻¹
  have hz : 0 < z := Real.rpow_pos_of_pos hc _
  have hpow : z ^ (params.q - 2) = crossingThreshold (params.N : ℝ) params.p params.q :=
    Real.rpow_inv_rpow hc.le (sub_pos.mpr hp.q_gt_two).ne'
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have h1 := hm.lt_iff_lt (mem_Ici.mpr hz.le) (mem_Ici.mpr hs.1.le)
  have h2 := hm.lt_iff_lt (mem_Ici.mpr hs.1.le) (mem_Ici.mpr hz.le)
  rw [hs.2.1] at h1 h2
  constructor
  · rw [← hpow, Real.rpow_lt_rpow_iff hz.le hs.1.le (sub_pos.mpr hp.q_gt_two)]
    exact h1.symm
  · rw [← hpow, Real.rpow_lt_rpow_iff hs.1.le hz.le (sub_pos.mpr hp.q_gt_two)]
    exact h2.symm

/-- The actual crossing LEVEL, obtained from the original nonlinearity. -/
theorem sourceCrossingLevel_pos {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2) : 0 < sourceCrossingLevel params := by
  have hz : 0 < (crossingThreshold (params.N : ℝ) params.p params.q) ^ (params.q - 2)⁻¹ :=
    Real.rpow_pos_of_pos (sourceCrossingThreshold_pos hp ha hp2) _
  exact add_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hz _)

/-- G3.2's single positive-sign threshold holds for the actual source Phi. -/
theorem sourcePhi_subcritical_pos_iff {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < sourcePhi params t ↔ sourceCrossingLevel params < t := by
  rw [sourcePhi, sub_pos, sourceRatio_deriv_eq_kPrime hp ht]
  exact (kPrime_subcritical_sign_iff hp.N_pos_real hp2 hp.q_pos hp.q_gt_p
    (newton_parameter_bounds hp ha).2
    (Real.rpow_nonneg (sourceAmplitude_branch_properties hp ht).1.le _)).trans
      (crossing_power_and_order hp ha hp2 ht).1

/-- The actual Phi factors into a strictly positive coefficient and the
exact distance of the amplitude power from the source threshold. -/
theorem sourcePhi_eq_crossing_factor {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePhi params t =
      ((params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
        2 * (params.N : ℝ) * params.p) *
        ((sourceAmplitude params t) ^ (params.q - 2) -
          crossingThreshold (params.N : ℝ) params.p params.q)) /
        (2 * (params.N : ℝ) * params.q * ((2 - params.p) +
          (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2))) := by
  have hA : (params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
      2 * (params.N : ℝ) * params.p) ≠ 0 :=
    (mul_pos (sub_pos.mpr hp.q_gt_p) (sub_pos.mpr (newton_parameter_bounds hp ha).2)).ne'
  have hc : (params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
      2 * (params.N : ℝ) * params.p) * crossingThreshold (params.N : ℝ) params.p params.q =
      params.q * (2 - params.p) * ((params.N : ℝ) * params.p - (params.N : ℝ) - 2) := by
    exact mul_div_cancel₀ _ hA
  rw [sourcePhi, sourceRatio_deriv_eq_kPrime hp ht,
    kPrime_sub_threshold hp.N_pos_real.ne' hp.q_pos.ne'
      (sourceAmplitude_denominator_pos hp ht).ne']
  congr 1
  rw [← hc]
  ring

/-- The negative side of the single crossing is paid from the actual
rational factor, with no positivity assumption about Y. -/
theorem sourcePhi_subcritical_neg_iff {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePhi params t < 0 ↔ t < sourceCrossingLevel params := by
  have hA : 0 < (params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
      2 * (params.N : ℝ) * params.p) :=
    mul_pos (sub_pos.mpr hp.q_gt_p) (sub_pos.mpr (newton_parameter_bounds hp ha).2)
  have hD : 0 < 2 * (params.N : ℝ) * params.q * ((2 - params.p) +
      (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hp.N_pos_real) hp.q_pos)
      (sourceAmplitude_denominator_pos hp ht)
  rw [sourcePhi_eq_crossing_factor hp ha hp2 ht]
  have he : ((params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
        2 * (params.N : ℝ) * params.p) *
        ((sourceAmplitude params t) ^ (params.q - 2) -
          crossingThreshold (params.N : ℝ) params.p params.q)) /
        (2 * (params.N : ℝ) * params.q * ((2 - params.p) +
          (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2))) < 0 ↔
      (sourceAmplitude params t) ^ (params.q - 2) <
        crossingThreshold (params.N : ℝ) params.p params.q := by
    constructor
    · intro h
      have hm := (div_lt_iff₀ hD).mp h
      simp only [zero_mul] at hm
      apply sub_neg.mp
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg hA.le (le_of_not_gt hn))) hm
    · intro h
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (sub_neg.mpr h)) hD
  exact he.trans (crossing_power_and_order hp ha hp2 ht).2

/-- The source Phi has exactly one zero on its actual positive source ray. -/
theorem sourcePhi_subcritical_zero_iff {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePhi params t = 0 ↔ t = sourceCrossingLevel params := by
  constructor
  · intro hz
    apply le_antisymm
    · apply le_of_not_gt
      intro h
      have hh := (sourcePhi_subcritical_pos_iff hp ha hp2 ht).mpr h
      rw [hz] at hh
      exact lt_irrefl _ hh
    · apply le_of_not_gt
      intro h
      have hh := (sourcePhi_subcritical_neg_iff hp ha hp2 ht).mpr h
      rw [hz] at hh
      exact lt_irrefl _ hh
  · intro heq
    apply le_antisymm
    · apply le_of_not_gt
      rw [sourcePhi_subcritical_pos_iff hp ha hp2 ht, heq]
      exact lt_irrefl _
    · apply le_of_not_gt
      rw [sourcePhi_subcritical_neg_iff hp ha hp2 ht, heq]
      exact lt_irrefl _

end TfcTf000.NewtonSourceSigns

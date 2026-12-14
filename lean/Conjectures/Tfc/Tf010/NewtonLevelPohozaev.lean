import Conjectures.Tfc.Tf010.NewtonInverseEquation
import Conjectures.Tfc.Tf010.NewtonPohozaev
import Conjectures.Tfc.Tf010.NewtonPrimitive
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
The exact rational G3 coefficients of the existing Newton proof. These signs
do not assert existence of the inverse profile or positivity of its Y function.
-/

noncomputable section

namespace TfcTf000.NewtonScalarSigns

def kPrime (p q x : ℝ) : ℝ :=
  ((2 - p) ^ 2 / 2 + (q - p) ^ 2 / q * x) / ((2 - p) + (q - p) * x)

def crossingThreshold (N p q : ℝ) : ℝ :=
  q * (2 - p) * (N * p - N - 2) / ((q - p) * ((N + 2) * q - 2 * N * p))

theorem primitive_factor_positive {p q : ℝ} (hp : 0 < p) (hq : 2 < q) :
    0 < (q - p) / q - (2 - p) / 2 := by
  have hq0 : 0 < q := by linarith
  have hid : (q - p) / q - (2 - p) / 2 = p * (q - 2) / (2 * q) := by
    field_simp [hq0.ne']
    <;> ring
  rw [hid]
  positivity

theorem kPrime_hasDerivAt {p q x : ℝ} (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    HasDerivAt (kPrime p q)
      ((2 - p) * (q - p) * ((q - p) / q - (2 - p) / 2) /
        ((2 - p) + (q - p) * x) ^ 2) x := by
  have hn := (hasDerivAt_const x ((2 - p) ^ 2 / 2)).add
    ((hasDerivAt_id x).const_mul ((q - p) ^ 2 / q))
  have hd := (hasDerivAt_const x (2 - p)).add ((hasDerivAt_id x).const_mul (q - p))
  apply (hn.div hd hden).congr_deriv
  dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
  field_simp [hq, hden]
  <;> ring

theorem kPrime_sub_tail {p q x : ℝ} (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    kPrime p q x - (q - p) / q =
      (p - 2) * ((q - p) / q - (2 - p) / 2) / ((2 - p) + (q - p) * x) := by
  unfold kPrime
  field_simp [hq, hden]
  <;> ring

theorem kPrime_ge_tail_of_compact {p q x : ℝ} (hp : 2 ≤ p) (hpq : p < q)
    (hden : 0 < (2 - p) + (q - p) * x) :
    (q - p) / q ≤ kPrime p q x := by
  have hq : 2 < q := lt_of_le_of_lt hp hpq
  have hpos := primitive_factor_positive (by linarith : 0 < p) hq
  have hid := kPrime_sub_tail (by linarith : q ≠ 0) hden.ne'
  have hnon : 0 ≤ (p - 2) * ((q - p) / q - (2 - p) / 2) /
      ((2 - p) + (q - p) * x) := div_nonneg (mul_nonneg (by linarith) hpos.le) hden.le
  linarith

theorem tail_above_dimension_threshold {N p q : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hadm : 2 * N * p < (N + 2) * q) :
    (N - 2) / (2 * N) < (q - p) / q := by
  apply (div_lt_div_iff₀ (by positivity : 0 < 2 * N) hq).2
  nlinarith

theorem kPrime_compact_strict_sign {N p q x : ℝ} (hN : 0 < N)
    (hp : 2 ≤ p) (hpq : p < q) (hadm : 2 * N * p < (N + 2) * q)
    (hden : 0 < (2 - p) + (q - p) * x) :
    (N - 2) / (2 * N) < kPrime p q x := by
  exact lt_of_lt_of_le (tail_above_dimension_threshold hN (by linarith) hadm)
    (kPrime_ge_tail_of_compact hp hpq hden)

theorem kPrime_at_jump {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    kPrime p q (q * (p - 2) / (2 * (q - p))) = 1 := by
  have hq : q ≠ 0 := by linarith
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hden : (2 - p) + (q - p) * (q * (p - 2) / (2 * (q - p))) =
      (p - 2) * (q - 2) / 2 := by
    field_simp [hqp]
    <;> ring
  have hdenpos : 0 < (p - 2) * (q - 2) / 2 := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  unfold kPrime
  rw [hden]
  apply (div_eq_iff hdenpos.ne').2
  field_simp [hq, hqp]
  <;> ring

theorem crossingThreshold_pos {N p q : ℝ} (hN : 0 < N) (hp : p < 2)
    (hq : 0 < q) (hpq : p < q) (hlower : N + 2 < N * p)
    (hupper : 2 * N * p < (N + 2) * q) :
    0 < crossingThreshold N p q := by
  unfold crossingThreshold
  exact div_pos (mul_pos (mul_pos hq (sub_pos.mpr hp)) (by linarith))
    (mul_pos (sub_pos.mpr hpq) (by linarith))

/-- Exact single-crossing numerator, without an omitted lower-order term. -/
theorem kPrime_sub_threshold {N p q x : ℝ} (hN : N ≠ 0) (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    kPrime p q x - (N - 2) / (2 * N) =
      ((q - p) * ((N + 2) * q - 2 * N * p) * x - q * (2 - p) * (N * p - N - 2)) /
        (2 * N * q * ((2 - p) + (q - p) * x)) := by
  unfold kPrime
  field_simp [hN, hq, hden]
  <;> ring

theorem kPrime_subcritical_sign_iff {N p q x : ℝ} (hN : 0 < N)
    (hp : p < 2) (hq : 0 < q) (hpq : p < q)
    (hupper : 2 * N * p < (N + 2) * q) (hx : 0 ≤ x) :
    (N - 2) / (2 * N) < kPrime p q x ↔ crossingThreshold N p q < x := by
  have hden : 0 < (2 - p) + (q - p) * x := by
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hp) (mul_nonneg (sub_pos.mpr hpq).le hx)
  have hA : 0 < (q - p) * ((N + 2) * q - 2 * N * p) :=
    mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hupper)
  rw [← sub_pos, kPrime_sub_threshold hN.ne' hq.ne' hden.ne',
    div_pos_iff_of_pos_right (by positivity : 0 < 2 * N * q * ((2 - p) + (q - p) * x)),
    sub_pos]
  unfold crossingThreshold
  rw [div_lt_iff₀ hA]
  ring_nf

end TfcTf000.NewtonScalarSigns
end
end


section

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
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual original radial and level Pohozaev consumers

F027 / G2.2--G2.5 and the literal compact boundary value G3.3. The genuine
original radius/speed equations and normalized primitive pay J and Y for the
unchanged Gamma potential. The actual origin slope expansion pays the center
limit. No J/Y equation, center limit or boundary datum is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonLevelPohozaev

open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceSigns TfcTf000.NewtonPohozaev

def radialSpeed (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ := -deriv (rayPotential params u theta) r

def actualRadialJ (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  radialJ (params.N : ℝ) (rayPotential params u theta) (radialSpeed params u theta)
    (sourcePrimitive params) (sourceRatio params)

def actualInverseJ (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  actualRadialJ params u theta (inverseRadius params u theta t)

def actualInverseY (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  levelY (params.N : ℝ) (inverseRadius params u theta) (inverseSpeed params u theta)
    (sourcePrimitive params) (sourceRatio params)

private theorem actual_level_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < t ∧ 0 < inverseRadius params u theta t ∧
      (params.p < 2 ∨ inverseRadius params u theta t < w.supportRadius) := by
  by_cases hp2 : params.p < 2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA, Or.inl hp2⟩
  · have hpc := le_of_not_gt hp2
    have htc : compactLevel params < t := by simpa only [sourceLevel, if_neg hp2] using ht
    have ht0 := (ground_compact_level_pos hu w hpc theta).trans htc
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA,
      Or.inr (ground_inverseRadius_lt_support hu hN ha w hpc theta htc htA)⟩

private theorem primitive_eq_reaction_mul_ratio {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePrimitive params t = sourceReaction params t * sourceRatio params t := by
  simp only [sourceRatio]
  field_simp [(sourceReaction_pos hp ht).ne'] <;> ring

/-- Actual original radial identity G2.3 on the genuine interior. -/
theorem ground_radialJ_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    HasDerivAt (actualRadialJ params u theta)
      ((params.N : ℝ) * r ^ ((params.N : ℝ) - 1) * (radialSpeed params u theta r) ^ 2 *
        sourcePhi params (rayPotential params u theta r)) r := by
  have ht := ground_potential_above_sourceLevel hu hN ha w theta hr hi
  have hV : HasDerivAt (rayPotential params u theta) (-radialSpeed params u theta r) r := by
    change HasDerivAt (fun t : ℝ => potential params u (t • theta.1))
      (-(-deriv (fun t : ℝ => potential params u (t • theta.1)) r)) r
    simpa only [neg_neg] using
      (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr).differentiableAt.hasDerivAt
  have hw : HasDerivAt (radialSpeed params u theta)
      (sourceReaction params (rayPotential params u theta r) -
        ((params.N : ℝ) - 1) * radialSpeed params u theta r / r) r := by
    apply (ground_hasDerivAt_deriv_reaction hu hN ha w theta hr hi).neg.congr_deriv
    change -(-((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r -
        sourceReaction params (potential params u (r • theta.1))) =
      sourceReaction params (potential params u (r • theta.1)) -
        ((params.N : ℝ) - 1) * (-deriv (fun t : ℝ => potential params u (t • theta.1)) r) / r
    ring
  exact radialJ_hasDerivAt hu.isAdmissible.N_pos_real.ne' hr hV hw
    (sourcePrimitive_hasDerivAt hu.isAdmissible ht)
    ((sourceRatio_hasDerivAt hu.isAdmissible ht).differentiableAt.hasDerivAt)
    (primitive_eq_reaction_mul_ratio hu.isAdmissible ht)

/-- The actual level quotient is exactly G2.2; its denominator is the actual
positive original integrated mass, by the frozen inverse-mass theorem. -/
theorem ground_inverseJ_div_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    actualInverseJ params u theta t / inverseMass params u theta t =
      actualInverseY params u theta t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have heq := (ground_inverseRadius_mem_and_right hu w theta hi.1 htA.le).2
  have h := radialJ_quotient (N := (params.N : ℝ))
    (V := rayPotential params u theta) (w := radialSpeed params u theta)
    (H := sourcePrimitive params) (K := sourceRatio params) hi.2.1 hw.ne'
  rw [heq] at h
  exact h

/-- Multiply the genuine quotient by its positive actual mass. -/
theorem ground_inverseJ_eq_mass_mul_Y {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    actualInverseJ params u theta t =
      inverseMass params u theta t * actualInverseY params u theta t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  have hm := ground_inverseMass_pos hu hN ha w theta hi.1 htA
  have h := (div_eq_iff hm.ne').mp (ground_inverseJ_div_mass hu hN ha w theta ht htA)
  simpa only [mul_comm] using h

/-- The actual level J satisfies J'=-N*mu*Phi. -/
theorem ground_inverseJ_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (actualInverseJ params u theta)
      (-(params.N : ℝ) * inverseMass params u theta t * sourcePhi params t) t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have h := (ground_radialJ_hasDerivAt hu hN ha w theta hi.2.1 hi.2.2).comp t
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA)
  apply h.congr_deriv
  rw [(ground_inverseRadius_mem_and_right hu w theta hi.1 htA.le).2]
  change ((params.N : ℝ) * (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
      (inverseSpeed params u theta t) ^ 2 * sourcePhi params t) *
      (-1 / inverseSpeed params u theta t) = _
  simp only [inverseMass]
  field_simp [hw.ne'] <;> ring

/-- Actual level identity G2.4 uses the genuine radius/speed equations and
the proved normalized H'=F and literal K=H/F derivative. -/
theorem ground_inverseY_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (actualInverseY params u theta)
      (-(params.N : ℝ) * sourcePhi params t + sourceReaction params t /
        (inverseSpeed params u theta t) ^ 2 * actualInverseY params u theta t) t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  exact levelY_hasDerivAt hu.isAdmissible.N_pos_real.ne' hi.2.1.ne'
    (ground_inverseSpeed_pos hu hN ha w theta hi.1 htA).ne'
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA)
    (ground_inverseSpeed_hasDerivAt hu hN ha w theta ht htA)
    (sourcePrimitive_hasDerivAt hu.isAdmissible ht)
    ((sourceRatio_hasDerivAt hu.isAdmissible ht).differentiableAt.hasDerivAt)
    (primitive_eq_reaction_mul_ratio hu.isAdmissible ht)

private theorem inverseRadius_tendsto_center_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[<] potential params u 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨ground_inverseRadius_tendsto_center hu hN ha w theta, ?_⟩
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht ht0
  exact ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)

/-- The actual inverse speed has its source-derived center coefficient.
The original density limit and radius inverse limit are paid dependencies. -/
theorem ground_inverseSpeed_div_radius_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => inverseSpeed params u theta t / inverseRadius params u theta t)
      (𝓝[<] potential params u 0)
      (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ))) := by
  have h := (ground_deriv_div_tendsto_center_reaction hu hN ha w theta).neg.comp
    (inverseRadius_tendsto_center_right hu hN ha w theta)
  change Tendsto (fun t : ℝ => -deriv (fun r : ℝ => potential params u (r • theta.1))
      (inverseRadius params u theta t) / inverseRadius params u theta t)
    (𝓝[<] potential params u 0)
    (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ)))
  simpa only [Function.comp_def, neg_div, neg_neg] using h

/-- Genuine speed tends to zero as the level tends to the actual center. -/
theorem ground_inverseSpeed_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseSpeed params u theta) (𝓝[<] potential params u 0) (𝓝 0) := by
  have h := (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta).mul
    (ground_inverseRadius_tendsto_center hu hN ha w theta)
  simp only [mul_zero] at h
  apply h.congr'
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht ht0
  exact div_mul_cancel₀ _ (ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)).ne'

/-- Exact source center limit G2.5. The totalized value Y(A) is not used;
only the physical one-sided limit from actual interior levels is asserted. -/
theorem ground_inverseY_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (actualInverseY params u theta) (𝓝[<] potential params u 0) (𝓝 0) := by
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hA
  have hc := div_pos hF hu.isAdmissible.N_pos_real
  have hrw : Tendsto (fun t : ℝ => inverseRadius params u theta t / inverseSpeed params u theta t)
      (𝓝[<] potential params u 0)
      (𝓝 ((params.N : ℝ) / sourceReaction params (potential params u 0))) := by
    simpa only [inv_div] using
      (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta).inv₀ hc.ne'
  have hH : Tendsto (sourcePrimitive params) (𝓝[<] potential params u 0)
      (𝓝 (sourcePrimitive params (potential params u 0))) :=
    (sourcePrimitive_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hK : Tendsto (sourceRatio params) (𝓝[<] potential params u 0)
      (𝓝 (sourceRatio params (potential params u 0))) :=
    (sourceRatio_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hfirst := ((ground_inverseRadius_tendsto_center hu hN ha w theta).mul
    (ground_inverseSpeed_tendsto_center hu hN ha w theta)).div_const 2
  simp only [zero_mul, zero_div] at hfirst
  have h := (hfirst.add (hrw.mul hH)).sub (hK.const_mul (params.N : ℝ))
  have he : (0 : ℝ) + (params.N : ℝ) / sourceReaction params (potential params u 0) *
      sourcePrimitive params (potential params u 0) -
      (params.N : ℝ) * sourceRatio params (potential params u 0) = 0 := by
    simp only [sourceRatio, div_eq_mul_inv]
    ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    simp only [actualInverseY, levelY, div_eq_mul_inv]
    ring)

/-- Actual compact boundary G3.3, with the literal support radius and flux,
independent of that radius. No supplied boundary data are accepted. -/
theorem ground_inverseY_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    actualInverseY params u theta (sourceLevel params) =
      ((params.N : ℝ) - 2) * sourceLevel params / 2 := by
  have he : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hR := (ground_compact_boundary hu w hp2 theta).1
  have hw : inverseSpeed params u theta (compactLevel params) =
      ((params.N : ℝ) - 2) * compactLevel params / w.supportRadius := by
    change -deriv (fun r : ℝ => potential params u (r • theta.1))
      (inverseRadius params u theta (compactLevel params)) = _
    rw [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta]
    rw [ground_compact_boundary_flux hu hN ha w hp2 theta]
    ring
  rw [he]
  exact compact_boundary_levelY hR.ne'
    (ground_inverseRadius_compact_boundary hu hN ha w hp2 theta) hw
    (by simpa only [he] using sourcePrimitive_at_sourceLevel hu.isAdmissible)
    (by simpa only [he] using sourceRatio_at_sourceLevel hu.isAdmissible)

/-- At the physical center the actual radial J is zero. -/
theorem ground_radialJ_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (theta : UnitSphere params.N) :
    actualRadialJ params u theta 0 = 0 := by
  have hn1 : (0 : ℝ) < (params.N : ℝ) - 1 := by
    have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
    linarith
  simp only [actualRadialJ, radialJ, Real.zero_rpow hu.isAdmissible.N_pos_real.ne',
    Real.zero_rpow hn1.ne', zero_mul, mul_zero, sub_zero]

end TfcTf000.NewtonLevelPohozaev
end
end

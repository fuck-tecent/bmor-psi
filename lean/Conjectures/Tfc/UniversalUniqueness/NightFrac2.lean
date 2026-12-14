import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightFrac1
import Conjectures.Tfc.UniversalUniqueness.NightMass1
import Conjectures.Tfc.UniversalUniqueness.NightNewton1

-- TF006 quadratic fractional case with the common Newton and mass definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem rieszExtension_spatial_gradient_energy_bound {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu : nu ≤ alpha) (hnu1 : nu < 1)
    {rho : Profile N} (hrho : Integrable rho (lebesgue N))
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y) x‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * (∫ z, ‖rho z‖ ∂lebesgue N) +
        energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hs : 0 < (1 - nu) / 2 := by linarith
  have hrow := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hPk : Integrable (fun z : Space N => poissonKernel N ((1 - nu) / 2) (x - z) y)
      (lebesgue N) := (poissonKernel_integrable N hs hy).comp_sub_left x
  have hA := hrho.norm.const_mul (rieszConstant N alpha * ((N : ℝ) - alpha))
  have hB := hPk.const_mul (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1))
  rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
  calc
    _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
        (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
          poissonKernel N ((1 - nu) / 2) (x - z) y ∂lebesgue N := by
      apply integral_mono_ae hrow.norm (hA.add hB)
      apply Eventually.of_forall
      intro z
      change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤
        rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
          (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
            poissonKernel N ((1 - nu) / 2) (x - z) y
      rw [norm_smul]
      have hcoef : 0 ≤ energyKernelPoissonCoefficient N alpha nu :=
        (energyKernelPoissonCoefficient_pos ha haN hnu1).le
      have hprod : 0 ≤ energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
          poissonKernel N ((1 - nu) / 2) (x - z) y :=
        mul_nonneg (mul_nonneg hcoef (Real.rpow_nonneg hy.le _))
          (poissonKernel_pos N hs (x - z) hy).le
      calc
        _ ≤ ‖rho z‖ * (rieszConstant N alpha * ((N : ℝ) - alpha) +
            energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) :=
          mul_le_mul_of_nonneg_left
            ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans
              (rieszGradientEnvelope_poisson_bound ha haN hnu hnu1 (x - z) hy))
            (norm_nonneg _)
        _ = rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
            (energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) * ‖rho z‖ := by ring
        _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
            (energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) * C :=
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC z) hprod))
        _ = _ := by ring
    _ = (∫ z, rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ ∂lebesgue N) +
        (∫ z, (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
          poissonKernel N ((1 - nu) / 2) (x - z) y ∂lebesgue N) := by
      simpa only [Pi.add_apply] using integral_add hA hB
    _ = _ := by
      rw [integral_const_mul, integral_const_mul,
        integral_sub_left_eq_self (fun z : Space N => poissonKernel N ((1 - nu) / 2) z y)
          (lebesgue N) x,
        poissonKernel_integral N hs hy, mul_one]

theorem ground_rieszExtension_spatial_gradient_energy_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      ‖fderiv ℝ (fun z : Space params.N =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ≤
        C * (1 + y ^ (energyNearExponent params.alpha - 1)) := by
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have ha2 : params.alpha < 2 := hp.2.2.1
  have hnu := energyNearExponent_bounds ha ha2
  obtain ⟨K, hK, hKbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  let A : ℝ := rieszConstant params.N params.alpha * ((params.N : ℝ) - params.alpha) *
    (∫ z, ‖plasmaDensity (params := params) w z‖ ∂lebesgue params.N)
  let B : ℝ := energyKernelPoissonCoefficient params.N params.alpha
    (energyNearExponent params.alpha) * K
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (integral_nonneg fun _ => norm_nonneg _)
  have hB : 0 ≤ B :=
    mul_nonneg (energyKernelPoissonCoefficient_pos ha haN hnu.2.2.2).le hK
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro x y hy
  have h := rieszExtension_spatial_gradient_energy_bound ha haN hnu.2.2.1.le hnu.2.2.2
    (plasmaDensity_integrable w hu hp.p_eq_two) hKbound x hy
  change ‖fderiv ℝ (fun z : Space params.N =>
    rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ≤
      (A + B) * (1 + y ^ (energyNearExponent params.alpha - 1))
  calc
    _ ≤ A + B * y ^ (energyNearExponent params.alpha - 1) := h
    _ ≤ _ := by nlinarith [mul_nonneg hA (Real.rpow_nonneg hy.le (energyNearExponent params.alpha - 1))]

theorem ground_weighted_gradient_near_majorant {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioc 0 1) ∧
      (∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ b y) ∧
      ∀ x : Space params.N, ∀ y ∈ Ioc (0 : ℝ) 1,
        y ^ (1 - params.alpha) *
          (‖fderiv ℝ (fun z : Space params.N =>
              rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ^ 2 +
            ‖deriv (fun t : ℝ =>
              rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ^ 2) ≤ b y := by
  obtain ⟨C, hC, hCbound⟩ := ground_rieszExtension_spatial_gradient_energy_bound hp w hu
  obtain ⟨D, hD, hDbound⟩ := ground_rieszExtension_height_gradient_bound hp w hu
  have ha := hp.isAdmissible.alpha_pos
  have ha2 : params.alpha < 2 := hp.2.2.1
  have hI := energyNear_square_weights_integrable ha ha2
  let b : ℝ → ℝ := fun y =>
    C ^ 2 * (y ^ (1 - params.alpha) * (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
    D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
  refine ⟨b, ?_, ?_, ?_⟩
  · convert (hI.1.const_mul (C ^ 2)).add (hI.2.const_mul (D ^ 2)) using 1 <;> rfl
  · intro y hy
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    change 0 ≤ C ^ 2 * (y ^ (1 - params.alpha) *
      (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
        D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
    exact add_nonneg
      (mul_nonneg (sq_nonneg C) (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _)))
      (mul_nonneg (sq_nonneg D) (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _)))
  · intro x y hy
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    have hg := hCbound x y hypos
    have hh := hDbound x y hypos
    have hgsq : ‖fderiv ℝ (fun z : Space params.N =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ^ 2 ≤
        (C * (1 + y ^ (energyNearExponent params.alpha - 1))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hhsq : ‖deriv (fun t : ℝ =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ^ 2 ≤
        (D * y ^ (params.alpha - 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh 2
    have h := mul_le_mul_of_nonneg_left (add_le_add hgsq hhsq)
      (Real.rpow_nonneg hypos.le (1 - params.alpha))
    change _ ≤ C ^ 2 * (y ^ (1 - params.alpha) *
      (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
        D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
    exact h.trans_eq (by ring)

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary

def weightedGradientEnergyDensity {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (p : Space N × ℝ) : ℝ :=
  p.2 ^ (1 - alpha) *
    (‖fderiv ℝ (fun x : Space N => rieszExtension alpha rho x p.2) p.1‖ ^ 2 +
      ‖deriv (fun y : ℝ => rieszExtension alpha rho p.1 y) p.2‖ ^ 2)

theorem weightedGradientEnergyDensity_nonneg {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    0 ≤ weightedGradientEnergyDensity alpha rho (x, y) := by
  exact mul_nonneg (Real.rpow_nonneg hy.le _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem joint_gradient_rows_stronglyMeasurable {N : ℕ} (alpha : ℝ)
    {rho : Profile N} (hrho : Continuous rho) :
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N) ∧
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hx : Measurable (fun p : (Space N × ℝ) × Space N => p.1.1 - p.2) :=
    measurable_fst.fst.sub measurable_snd
  have hy : Measurable (fun p : (Space N × ℝ) × Space N => p.1.2) :=
    measurable_fst.snd
  have hB : Measurable (fun p : (Space N × ℝ) × Space N =>
      ‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) :=
    (hx.norm.pow_const (2 : ℕ)).add (hy.pow_const (2 : ℕ))
  have hR : Measurable (fun p : (Space N × ℝ) × Space N => rho p.2) :=
    hrho.measurable.comp measurable_snd
  have hscale : Measurable (fun p : (Space N × ℝ) × Space N =>
      rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) :=
    measurable_const.mul (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))
  have hinner : Measurable (fun p : (Space N × ℝ) × Space N =>
      innerSL ℝ (p.1.1 - p.2)) :=
    (innerSL ℝ).continuous.measurable.comp hx
  have hG : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      rho p.2 • extendedRieszSpatialGradient N alpha (p.1.1 - p.2) p.1.2) := by
    convert (hR.smul (hscale.smul hinner)).stronglyMeasurable using 1 <;> rfl
  have hD : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      extendedRieszHeightDerivative N alpha (p.1.1 - p.2) p.1.2 * rho p.2) := by
    convert (((measurable_const.mul hy).mul
      (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))).mul hR).stronglyMeasurable using 1 <;> rfl
  exact ⟨hG.integral_prod_right', hD.integral_prod_right'⟩

theorem weightedGradientEnergyDensity_aestronglyMeasurable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hrhoC : Continuous rho)
    (mu : Measure (Space N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable (weightedGradientEnergyDensity alpha rho)
      (mu.prod (volume.restrict T)) := by
  obtain ⟨hG, hD⟩ := joint_gradient_rows_stronglyMeasurable alpha hrhoC
  have hJ : Measurable (fun p : Space N × ℝ =>
      p.2 ^ (1 - alpha) *
        (‖∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N‖ ^ 2 +
          ‖∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N‖ ^ 2)) :=
    (measurable_snd.pow_const (1 - alpha)).mul
      ((hG.norm.measurable.pow_const (2 : ℕ)).add
        (hD.norm.measurable.pow_const (2 : ℕ)))
  have hAE : ∀ᵐ p : Space N × ℝ ∂mu.prod (volume.restrict T), p.2 ∈ T :=
    (Measure.ae_prod_iff_ae_ae (hT.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem hT)
  apply hJ.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [hAE] with p hp
  rw [weightedGradientEnergyDensity,
    rieszExtension_fderiv_spatial ha haN hrho p.1 (hTpos p.2 hp),
    rieszExtension_deriv_height ha haN hrho p.1 (hTpos p.2 hp)]

theorem ground_weightedGradientEnergyDensity_aestronglyMeasurable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (mu : Measure (Space params.N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (mu.prod (volume.restrict T)) :=
  weightedGradientEnergyDensity_aestronglyMeasurable
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two)
    (plasmaDensity_continuous w hu hp.p_eq_two) mu hT hTpos

theorem ground_weightedGradientEnergy_near_closedBall_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (R : ℝ) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (((lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue params.N) := by
    unfold lebesgue
    infer_instance
  let mu : Measure (Space params.N) :=
    (lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)
  letI : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  obtain ⟨b, hbI, hb0, hb⟩ := ground_weighted_gradient_near_majorant hp w hu
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu mu (T := Ioc (0 : ℝ) 1)
    measurableSet_Ioc (fun y hy => (mem_Ioc.mp hy).1)
  have hAE : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
  apply (hbI.comp_snd mu).mono' hM
  filter_upwards [hAE] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha
      (plasmaDensity (params := params) w) p.1 (mem_Ioc.mp hp).1)]
  exact hb p.1 p.2 hp

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def energySpatialTailCoefficient (N : ℕ) (alpha : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1)

theorem norm_rpow_spatial_tail_integrable {N : ℕ} (hN : 1 ≤ N) {e R : ℝ}
    (hR : 0 < R) (he : (N : ℝ) + e < 0) :
    IntegrableOn (fun x : Space N => ‖x‖ ^ e)
      (Metric.closedBall (0 : Space N) R)ᶜ (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : ℝ → ℝ := (Ioi R).indicator (fun r : ℝ => r ^ e)
  have hexp : (N : ℝ) - 1 + e < -1 := by linarith
  have htail : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 + e)) (Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt hexp hR
  have hscalar : Integrable ((Ioi R).indicator
      (fun r : ℝ => r ^ ((N : ℝ) - 1 + e))) volume :=
    htail.integrable_indicator measurableSet_Ioi
  have hweighted : IntegrableOn (fun r : ℝ => r ^ (N - 1) * f r) (Ioi 0) volume := by
    apply hscalar.integrableOn.congr_fun _ measurableSet_Ioi
    intro r hr
    by_cases hrR : r ∈ Ioi R
    · simp only [f, indicator_of_mem hrR]
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_add (mem_Ioi.mp hr)]
    · simp only [f, indicator_of_notMem hrR, mul_zero]
  have hradial : Integrable (fun x : Space N => f ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).2
      (by simpa [Space, smul_eq_mul] using hweighted)
  apply (integrable_indicator_iff measurableSet_closedBall.compl).1
  apply hradial.congr
  filter_upwards [] with x
  by_cases hx : x ∈ (Metric.closedBall (0 : Space N) R)ᶜ
  · have hxR : ‖x‖ ∈ Ioi R := by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi] using hx
    simp only [f, indicator_of_mem hxR, indicator_of_mem hx]
  · have hxR : ‖x‖ ∉ Ioi R := by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi] using hx
    simp only [f, indicator_of_notMem hxR, indicator_of_notMem hx]

private theorem rieszGradientEnvelope_source_tail {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hR : 0 < R)
    (x z : Space N) (hx : 2 * R ≤ ‖x‖) (hz : ‖z‖ < R) {y : ℝ} (hy : 0 < y) :
    rieszGradientEnvelope N alpha (x - z) y ≤
      energySpatialTailCoefficient N alpha * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hhpos : 0 < ‖x‖ / 2 := half_pos hxpos
  have hdist : ‖x‖ / 2 ≤ ‖x - z‖ := by
    have h := norm_sub_norm_le x z
    linarith
  have hbase : (‖x‖ / 2) ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 :=
    (pow_le_pow_left₀ hhpos.le hdist 2).trans (le_add_of_nonneg_right (sq_nonneg y))
  have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hhpos) hbase
    (by linarith : (alpha - (N : ℝ) - 1) / 2 ≤ 0)
  have heq : ((‖x‖ / 2) ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2) =
      (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [← Real.rpow_natCast (‖x‖ / 2) 2, ← Real.rpow_mul hhpos.le]
    have he : (2 : ℝ) * ((alpha - (N : ℝ) - 1) / 2) = alpha - (N : ℝ) - 1 := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he]
    have hh : ‖x‖ / 2 = (1 / 2 : ℝ) * ‖x‖ := by ring
    rw [hh, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg x)]
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  unfold rieszGradientEnvelope energySpatialTailCoefficient
  exact (mul_le_mul_of_nonneg_left (hpow.trans_eq heq) hc).trans_eq (by ring)

theorem rieszExtension_gradient_spatial_tail_bound {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hR : 0 < R)
    (hsupp : ∀ z : Space N, R ≤ ‖z‖ → rho z = 0)
    (x : Space N) (hx : 2 * R ≤ ‖x‖) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun z : Space N => rieszExtension alpha rho z y) x‖ ≤
        energySpatialTailCoefficient N alpha * (∫ z, ‖rho z‖ ∂lebesgue N) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) ∧
    ‖deriv (fun t : ℝ => rieszExtension alpha rho x t) y‖ ≤
        energySpatialTailCoefficient N alpha * (∫ z, ‖rho z‖ ∂lebesgue N) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  let C : ℝ := energySpatialTailCoefficient N alpha * ‖x‖ ^ (alpha - (N : ℝ) - 1)
  have hmajor : Integrable (fun z : Space N => C * ‖rho z‖) (lebesgue N) :=
    hrho.norm.const_mul C
  have hG := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hD := (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
  have henv (z : Space N) (hz : rho z ≠ 0) :
      rieszGradientEnvelope N alpha (x - z) y ≤ C := by
    have hzR : ‖z‖ < R := lt_of_not_ge fun hzR => hz (hsupp z hzR)
    exact rieszGradientEnvelope_source_tail ha haN hR x z hx hzR hy
  constructor
  · rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * ‖rho z‖ ∂lebesgue N := by
        apply integral_mono_ae hG.norm hmajor
        apply Eventually.of_forall
        intro z
        change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤ C * ‖rho z‖
        by_cases hz : rho z = 0
        · simp only [hz, zero_smul, norm_zero, mul_zero, le_refl]
        · rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans (henv z hz))
            (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring
  · rw [rieszExtension_deriv_height ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * ‖rho z‖ ∂lebesgue N := by
        apply integral_mono_ae hD.norm hmajor
        apply Eventually.of_forall
        intro z
        change ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ≤ C * ‖rho z‖
        by_cases hz : rho z = 0
        · simp only [hz, mul_zero, norm_zero, le_refl]
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            ((extendedRieszHeightDerivative_energy_bound ha haN (x - z) hy).trans (henv z hz))
            (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring

theorem ground_weightedGradientEnergy_near_compl_closedBall_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ L : ℝ, 0 < L ∧
      Integrable
        (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
        (((lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) L)ᶜ).prod
          (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let R : ℝ := |w.supportRadius| + 1
  let L : ℝ := 2 * R
  let e : ℝ := params.alpha - (params.N : ℝ) - 1
  let C : ℝ := energySpatialTailCoefficient params.N params.alpha *
    (∫ z, ‖plasmaDensity (params := params) w z‖ ∂lebesgue params.N)
  let mu : Measure (Space params.N) :=
    (lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) L)ᶜ
  have hR : 0 < R := by dsimp only [R]; linarith [abs_nonneg w.supportRadius]
  have hL : 0 < L := by dsimp only [L]; positivity
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have ha2 : params.alpha < 2 := hp.2.2.1
  have he : (params.N : ℝ) + 2 * e < 0 := by dsimp only [e]; linarith
  have hX := (norm_rpow_spatial_tail_integrable hp.1 hL he).const_mul (2 * C ^ 2)
  have hY : IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith : -1 < 1 - params.alpha)).1
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu mu
    (T := Ioc (0 : ℝ) 1) measurableSet_Ioc (fun y hy => (mem_Ioc.mp hy).1)
  have hAE_X : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.1 ∈ (Metric.closedBall (0 : Space params.N) L)ᶜ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.compl.preimage measurable_fst)).2 (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
      exact Eventually.of_forall fun _ => hx)
  have hAE_Y : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
  refine ⟨L, hL, ?_⟩
  apply (hX.mul_prod hY).mono' hM
  filter_upwards [hAE_X, hAE_Y] with p hx hy
  have hypos : 0 < p.2 := (mem_Ioc.mp hy).1
  have hxnorm : L < ‖p.1‖ := by
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hsupp : ∀ z : Space params.N, R ≤ ‖z‖ → plasmaDensity (params := params) w z = 0 := by
    intro z hz
    apply plasmaDensity_zero_exterior w
    have hw := le_abs_self w.supportRadius
    dsimp only [R] at hz
    linarith
  have h := rieszExtension_gradient_spatial_tail_bound ha haN
    (plasmaDensity_integrable w hu hp.p_eq_two) hR hsupp p.1 hxnorm.le hypos
  have hG := pow_le_pow_left₀ (norm_nonneg _) h.1 2
  have hD := pow_le_pow_left₀ (norm_nonneg _) h.2 2
  have hpow : (C * ‖p.1‖ ^ e) ^ 2 = C ^ 2 * ‖p.1‖ ^ (2 * e) := by
    rw [mul_pow, ← Real.rpow_natCast (‖p.1‖ ^ e) 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha (plasmaDensity (params := params) w) p.1 hypos)]
  change p.2 ^ (1 - params.alpha) *
    (‖fderiv ℝ (fun z : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) z p.2) p.1‖ ^ 2 +
      ‖deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) p.1 t) p.2‖ ^ 2) ≤
    (2 * C ^ 2 * ‖p.1‖ ^ (2 * e)) * p.2 ^ (1 - params.alpha)
  have hs := mul_le_mul_of_nonneg_left (add_le_add hG hD)
    (Real.rpow_nonneg hypos.le (1 - params.alpha))
  change _ ≤ p.2 ^ (1 - params.alpha) * ((C * ‖p.1‖ ^ e) ^ 2 + (C * ‖p.1‖ ^ e) ^ 2) at hs
  rw [hpow] at hs
  exact hs.trans_eq (by ring)

theorem ground_weightedGradientEnergy_near_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      ((lebesgue params.N).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  obtain ⟨L, hL, hfar⟩ := ground_weightedGradientEnergy_near_compl_closedBall_integrable hp w hu
  have hnear := ground_weightedGradientEnergy_near_closedBall_integrable hp w hu L
  have hsum := hnear.add_measure hfar
  rw [← Measure.add_prod, Measure.restrict_add_restrict_compl measurableSet_closedBall] at hsum
  exact hsum

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def energyFarPoissonOrder (N : ℕ) (alpha : ℝ) : ℝ := (N : ℝ) / 2 + 1 - alpha

def energyFarKernelCoefficient (N : ℕ) (alpha : ℝ) : ℝ :=
  (rieszConstant N alpha * ((N : ℝ) - alpha)) ^ 2 /
    poissonConstant N (energyFarPoissonOrder N alpha)

def weightedEnvelopeEnergyDensity {N : ℕ} (alpha : ℝ) (p : Space N × ℝ) : ℝ :=
  p.2 ^ (1 - alpha) * (rieszGradientEnvelope N alpha p.1 p.2) ^ 2

theorem energyFarPoissonOrder_pos {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) (ha2 : alpha < 2) :
    0 < energyFarPoissonOrder N alpha := by
  unfold energyFarPoissonOrder
  linarith

theorem rieszGradientEnvelope_sq_poisson (N : ℕ) {alpha : ℝ}
    (hs : 0 < energyFarPoissonOrder N alpha) (x : Space N) {y : ℝ} (hy : 0 < y) :
    (rieszGradientEnvelope N alpha x y) ^ 2 =
      energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2) *
        poissonKernel N (energyFarPoissonOrder N alpha) x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hsq : (rieszGradientEnvelope N alpha x y) ^ 2 =
      (rieszConstant N alpha * ((N : ℝ) - alpha)) ^ 2 *
        (‖x‖ ^ 2 + y ^ 2) ^ (alpha - (N : ℝ) - 1) := by
    unfold rieszGradientEnvelope
    rw [mul_pow, ← Real.rpow_natCast
      ((‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul hB.le]
    congr 2
    norm_num only [Nat.cast_ofNat]
    ring
  have hpow : -((N : ℝ) + 2 * energyFarPoissonOrder N alpha) / 2 =
      alpha - (N : ℝ) - 1 := by unfold energyFarPoissonOrder; ring
  have hsum : 2 * alpha - (N : ℝ) - 2 + 2 * energyFarPoissonOrder N alpha = 0 := by
    unfold energyFarPoissonOrder
    ring
  have hcancel : y ^ (2 * alpha - (N : ℝ) - 2) *
      y ^ (2 * energyFarPoissonOrder N alpha) = 1 := by
    rw [← Real.rpow_add hy, hsum, Real.rpow_zero]
  have hP : y ^ (2 * alpha - (N : ℝ) - 2) *
      poissonKernel N (energyFarPoissonOrder N alpha) x y =
      poissonConstant N (energyFarPoissonOrder N alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ (alpha - (N : ℝ) - 1) := by
    unfold poissonKernel
    rw [hpow]
    calc
      _ = poissonConstant N (energyFarPoissonOrder N alpha) *
          (y ^ (2 * alpha - (N : ℝ) - 2) * y ^ (2 * energyFarPoissonOrder N alpha)) *
            (‖x‖ ^ 2 + y ^ 2) ^ (alpha - (N : ℝ) - 1) := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [hsq]
  have hPc := (poissonConstant_pos (N := N) hs).ne'
  calc
    _ = energyFarKernelCoefficient N alpha *
        (poissonConstant N (energyFarPoissonOrder N alpha) *
          (‖x‖ ^ 2 + y ^ 2) ^ (alpha - (N : ℝ) - 1)) := by
      unfold energyFarKernelCoefficient
      field_simp [hPc]
    _ = _ := by rw [← hP]; ring

theorem rieszGradientEnvelope_sq_integrable (N : ℕ) {alpha : ℝ}
    (hs : 0 < energyFarPoissonOrder N alpha) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : Space N => (rieszGradientEnvelope N alpha x y) ^ 2) (lebesgue N) := by
  apply ((poissonKernel_integrable N hs hy).const_mul
    (energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2))).congr
  exact Eventually.of_forall fun x => (rieszGradientEnvelope_sq_poisson N hs x hy).symm

theorem rieszGradientEnvelope_sq_integral (N : ℕ) {alpha : ℝ}
    (hs : 0 < energyFarPoissonOrder N alpha) {y : ℝ} (hy : 0 < y) :
    (∫ x : Space N, (rieszGradientEnvelope N alpha x y) ^ 2 ∂lebesgue N) =
      energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2) := by
  have hI := rieszGradientEnvelope_sq_integrable N hs hy
  calc
    _ = ∫ x : Space N,
        (energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2)) *
          poissonKernel N (energyFarPoissonOrder N alpha) x y ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => rieszGradientEnvelope_sq_poisson N hs x hy
    _ = _ := by rw [integral_const_mul, poissonKernel_integral N hs hy, mul_one]

theorem weightedEnvelopeEnergy_far_integrable {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) (ha2 : alpha < 2) :
    Integrable (weightedEnvelopeEnergyDensity (N := N) alpha)
      ((lebesgue N).prod (volume.restrict (Ioi (1 : ℝ)))) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hs := energyFarPoissonOrder_pos haN ha2
  have hB : Measurable (fun p : Space N × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2) :=
    (measurable_fst.norm.pow_const (2 : ℕ)).add (measurable_snd.pow_const (2 : ℕ))
  have hE : Measurable (fun p : Space N × ℝ => rieszGradientEnvelope N alpha p.1 p.2) := by
    exact measurable_const.mul (hB.pow_const ((alpha - (N : ℝ) - 1) / 2))
  have hM : StronglyMeasurable (weightedEnvelopeEnergyDensity (N := N) alpha) := by
    convert ((measurable_snd.pow_const (1 - alpha)).mul
      (hE.pow_const (2 : ℕ))).stronglyMeasurable using 1 <;> rfl
  apply (integrable_prod_iff' hM.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := zero_lt_one.trans (mem_Ioi.mp hy)
    convert (rieszGradientEnvelope_sq_integrable N hs hypos).const_mul (y ^ (1 - alpha)) using 1 <;> rfl
  · apply ((energyFar_height_weight_integrable haN).const_mul
      (energyFarKernelCoefficient N alpha)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := zero_lt_one.trans (mem_Ioi.mp hy)
    have hrow := rieszGradientEnvelope_sq_integrable N hs hypos
    change energyFarKernelCoefficient N alpha * y ^ (alpha - (N : ℝ) - 1) =
      ∫ x : Space N, ‖y ^ (1 - alpha) * (rieszGradientEnvelope N alpha x y) ^ 2‖ ∂lebesgue N
    symm
    calc
      _ = ∫ x : Space N, y ^ (1 - alpha) * (rieszGradientEnvelope N alpha x y) ^ 2 ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _))
      _ = y ^ (1 - alpha) *
          (energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2)) := by
        rw [integral_const_mul, rieszGradientEnvelope_sq_integral N hs hypos]
      _ = energyFarKernelCoefficient N alpha * y ^ (alpha - (N : ℝ) - 1) := by
        calc
          _ = energyFarKernelCoefficient N alpha *
              (y ^ (1 - alpha) * y ^ (2 * alpha - (N : ℝ) - 2)) := by ring
          _ = _ := by rw [← Real.rpow_add hypos]; congr 2; ring

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem density_weighted_square_integral_le {X : Type*} [MeasurableSpace X]
    (mu : Measure X) {rho k : X → ℝ} (hrho : Integrable rho mu)
    (h0 : ∀ z, 0 ≤ rho z) (hM : 0 < ∫ z, rho z ∂mu)
    (hk : Integrable (fun z => rho z * k z) mu)
    (hk2 : Integrable (fun z => rho z * k z ^ 2) mu) :
    (∫ z, rho z * k z ∂mu) ^ 2 ≤
      (∫ z, rho z ∂mu) * (∫ z, rho z * k z ^ 2 ∂mu) := by
  let M : ℝ := ∫ z, rho z ∂mu
  let J : ℝ := ∫ z, rho z * k z ∂mu
  let Q : ℝ := ∫ z, rho z * k z ^ 2 ∂mu
  let a : ℝ := J / M
  have hMp : 0 < M := hM
  have hMa : a * M = J := div_mul_cancel₀ J hMp.ne'
  have hfin : Integrable (fun z => rho z * (k z - a) ^ 2) mu := by
    apply ((hk2.sub (hk.const_mul (2 * a))).add (hrho.const_mul (a ^ 2))).congr
    exact Eventually.of_forall fun z => by
      change rho z * k z ^ 2 - 2 * a * (rho z * k z) + a ^ 2 * rho z =
        rho z * (k z - a) ^ 2
      ring
  have heval : (∫ z, rho z * (k z - a) ^ 2 ∂mu) = Q - 2 * a * J + a ^ 2 * M := by
    calc
      _ = ∫ z, rho z * k z ^ 2 - 2 * a * (rho z * k z) + a ^ 2 * rho z ∂mu := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by ring
      _ = (∫ z, rho z * k z ^ 2 - 2 * a * (rho z * k z) ∂mu) +
          (∫ z, a ^ 2 * rho z ∂mu) := by
        simpa only [Pi.sub_apply, Pi.add_apply] using
          integral_add (hk2.sub (hk.const_mul (2 * a))) (hrho.const_mul (a ^ 2))
      _ = _ := by
        rw [integral_sub hk2 (hk.const_mul (2 * a)), integral_const_mul, integral_const_mul]
  have hnonneg : 0 ≤ Q - 2 * a * J + a ^ 2 * M := by
    rw [← heval]
    exact integral_nonneg fun z => mul_nonneg (h0 z) (sq_nonneg _)
  have hprod := mul_nonneg hMp.le hnonneg
  have hsquare : a ^ 2 * M ^ 2 = J ^ 2 := by
    calc
      _ = (a * M) ^ 2 := by ring
      _ = _ := by rw [hMa]
  have hmix : a * J * M = J ^ 2 := by
    calc
      _ = (a * M) * J := by ring
      _ = _ := by rw [hMa]; ring
  change J ^ 2 ≤ M * Q
  nlinarith

private theorem density_envelope_rows_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => rho z * rieszGradientEnvelope N alpha (x - z) y) (lebesgue N) ∧
    Integrable (fun z => rho z * (rieszGradientEnvelope N alpha (x - z) y) ^ 2) (lebesgue N) := by
  let K : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha) * y ^ (alpha - (N : ℝ) - 1)
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hK : 0 ≤ K := mul_nonneg hc (Real.rpow_nonneg hy.le _)
  have hB : Continuous (fun z : Space N => ‖x - z‖ ^ 2 + y ^ 2) :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hkC : Continuous (fun z : Space N => rieszGradientEnvelope N alpha (x - z) y) :=
    (hB.rpow_const (p := (alpha - (N : ℝ) - 1) / 2) (fun z => Or.inl (by
      have : 0 < ‖x - z‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x - z‖, sq_pos_of_pos hy]
      exact this.ne'))).const_mul _
  have hk0 (z : Space N) : 0 ≤ rieszGradientEnvelope N alpha (x - z) y :=
    mul_nonneg hc (Real.rpow_nonneg (by positivity : 0 ≤ ‖x - z‖ ^ 2 + y ^ 2) _)
  have hbound (z : Space N) : ‖rieszGradientEnvelope N alpha (x - z) y‖ ≤ K := by
    have hb : y ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg ‖x - z‖)
    have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) hb
      (by linarith : (alpha - (N : ℝ) - 1) / 2 ≤ 0)
    have heq : (y ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2) = y ^ (alpha - (N : ℝ) - 1) := by
      rw [← Real.rpow_two y, ← Real.rpow_mul hy.le]
      congr 1
      ring
    rw [Real.norm_of_nonneg (hk0 z)]
    exact mul_le_mul_of_nonneg_left (hpow.trans_eq heq) hc
  refine ⟨hrho.mul_bdd hkC.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall hbound), ?_⟩
  apply hrho.mul_bdd (c := K ^ 2) (hkC.pow 2).stronglyMeasurable.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖rieszGradientEnvelope N alpha (x - z) y ^ 2‖ ≤ K ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hb := hbound z
  rw [Real.norm_of_nonneg (hk0 z)] at hb
  exact pow_le_pow_left₀ (hk0 z) hb 2

theorem weightedGradientEnergyDensity_le_density_envelope {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (h0 : ∀ z, 0 ≤ rho z)
    (hM : 0 < ∫ z, rho z ∂lebesgue N) (x : Space N) {y : ℝ} (hy : 0 < y) :
    weightedGradientEnergyDensity alpha rho (x, y) ≤
      (2 * (∫ z, rho z ∂lebesgue N)) *
        (y ^ (1 - alpha) * (∫ z, rho z * (rieszGradientEnvelope N alpha (x - z) y) ^ 2 ∂lebesgue N)) := by
  obtain ⟨hkI, hk2I⟩ := density_envelope_rows_integrable ha haN hrho x hy
  let J : ℝ := ∫ z, rho z * rieszGradientEnvelope N alpha (x - z) y ∂lebesgue N
  have hJ0 : 0 ≤ J := integral_nonneg fun z => mul_nonneg (h0 z)
    (mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (Real.rpow_nonneg (by positivity : 0 ≤ ‖x - z‖ ^ 2 + y ^ 2) _))
  have hcs := density_weighted_square_integral_le (lebesgue N) hrho h0 hM hkI hk2I
  have hG : ‖fderiv ℝ (fun z : Space N => rieszExtension alpha rho z y) x‖ ≤ J := by
    have hrow := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
    rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ J := by
        apply integral_mono_ae hrow.norm hkI
        apply Eventually.of_forall
        intro z
        change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤
          rho z * rieszGradientEnvelope N alpha (x - z) y
        rw [norm_smul, Real.norm_of_nonneg (h0 z)]
        exact mul_le_mul_of_nonneg_left
          (extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy) (h0 z)
  have hD : ‖deriv (fun t : ℝ => rieszExtension alpha rho x t) y‖ ≤ J := by
    have hrow := (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
    rw [rieszExtension_deriv_height ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ J := by
        apply integral_mono_ae hrow.norm hkI
        apply Eventually.of_forall
        intro z
        change ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ≤
          rho z * rieszGradientEnvelope N alpha (x - z) y
        rw [norm_mul, Real.norm_of_nonneg (h0 z), mul_comm]
        exact mul_le_mul_of_nonneg_left
          (extendedRieszHeightDerivative_energy_bound ha haN (x - z) hy) (h0 z)
  have hG2 := (pow_le_pow_left₀ (norm_nonneg _) hG 2).trans hcs
  have hD2 := (pow_le_pow_left₀ (norm_nonneg _) hD 2).trans hcs
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hG2 hD2)
    (Real.rpow_nonneg hy.le (1 - alpha))
  exact hsum.trans_eq (by ring)

theorem weighted_density_envelope_far_integrable {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) (ha2 : alpha < 2) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hrhoC : Continuous rho) :
    Integrable (fun p : Space N × ℝ => p.2 ^ (1 - alpha) *
      (∫ z, rho z * (rieszGradientEnvelope N alpha (p.1 - z) p.2) ^ 2 ∂lebesgue N))
      ((lebesgue N).prod (volume.restrict (Ioi (1 : ℝ)))) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let eta : Measure (Space N × ℝ) := (lebesgue N).prod (volume.restrict (Ioi (1 : ℝ)))
  let S : Space N × (Space N × ℝ) → ℝ := fun p =>
    rho p.1 * weightedEnvelopeEnergyDensity alpha (p.2.1 - p.1, p.2.2)
  have hF := weightedEnvelopeEnergy_far_integrable haN ha2
  have hshift (z : Space N) :
      MeasurePreserving ((MeasurableEquiv.subRight z).prodCongr (MeasurableEquiv.refl ℝ)) eta eta :=
    (measurePreserving_sub_right (lebesgue N) z).prod
      (MeasurePreserving.id (volume.restrict (Ioi (1 : ℝ))))
  have hB : Measurable (fun p : Space N × (Space N × ℝ) => ‖p.2.1 - p.1‖ ^ 2 + p.2.2 ^ 2) :=
    ((measurable_snd.fst.sub measurable_fst).norm.pow_const (2 : ℕ)).add
      (measurable_snd.snd.pow_const (2 : ℕ))
  have hEnv : Measurable (fun p : Space N × (Space N × ℝ) =>
      rieszGradientEnvelope N alpha (p.2.1 - p.1) p.2.2) :=
    measurable_const.mul (hB.pow_const ((alpha - (N : ℝ) - 1) / 2))
  have hSm : StronglyMeasurable S := by
    convert ((hrhoC.measurable.comp measurable_fst).mul
      ((measurable_snd.snd.pow_const (1 - alpha)).mul
        (hEnv.pow_const (2 : ℕ)))).stronglyMeasurable using 1 <;> rfl
  have hS : Integrable S ((lebesgue N).prod eta) := by
    apply (integrable_prod_iff hSm.aestronglyMeasurable).2
    constructor
    · apply Eventually.of_forall
      intro z
      convert ((hshift z).integrable_comp_of_integrable hF).const_mul (rho z) using 1 <;> rfl
    · apply (hrho.norm.mul_const (∫ p, ‖weightedEnvelopeEnergyDensity (N := N) alpha p‖ ∂eta)).congr
      apply Eventually.of_forall
      intro z
      change ‖rho z‖ * (∫ p, ‖weightedEnvelopeEnergyDensity (N := N) alpha p‖ ∂eta) =
        ∫ p, ‖rho z * weightedEnvelopeEnergyDensity alpha (p.1 - z, p.2)‖ ∂eta
      symm
      simp_rw [norm_mul]
      rw [integral_const_mul]
      congr 1
      exact (hshift z).integral_comp
        ((MeasurableEquiv.subRight z).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
        (fun p : Space N × ℝ => ‖weightedEnvelopeEnergyDensity (N := N) alpha p‖)
  apply hS.integral_prod_right.congr
  apply Eventually.of_forall
  intro p
  change (∫ z, rho z * (p.2 ^ (1 - alpha) *
      (rieszGradientEnvelope N alpha (p.1 - z) p.2) ^ 2) ∂lebesgue N) =
    p.2 ^ (1 - alpha) * (∫ z, rho z * (rieszGradientEnvelope N alpha (p.1 - z) p.2) ^ 2 ∂lebesgue N)
  calc
    _ = ∫ z, p.2 ^ (1 - alpha) *
        (rho z * (rieszGradientEnvelope N alpha (p.1 - z) p.2) ^ 2) ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by ring
    _ = _ := integral_const_mul _ _

theorem ground_weightedGradientEnergy_far_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      ((lebesgue params.N).prod (volume.restrict (Ioi (1 : ℝ)))) := by
  have hrho := plasmaDensity_integrable w hu hp.p_eq_two
  have hI := weighted_density_envelope_far_integrable hp.isAdmissible.alpha_lt_N hp.2.2.1
    hrho (plasmaDensity_continuous w hu hp.p_eq_two)
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu (lebesgue params.N)
    (T := Ioi (1 : ℝ)) measurableSet_Ioi (fun y hy => zero_lt_one.trans (mem_Ioi.mp hy))
  apply (hI.const_mul (2 * (∫ z, plasmaDensity (params := params) w z ∂lebesgue params.N))).mono' hM
  have hAE : ∀ᵐ p : Space params.N × ℝ ∂(lebesgue params.N).prod (volume.restrict (Ioi (1 : ℝ))),
      1 < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hAE] with p hpY
  have hy : 0 < p.2 := zero_lt_one.trans hpY
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha (plasmaDensity (params := params) w) p.1 hy)]
  exact weightedGradientEnergyDensity_le_density_envelope hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N hrho (plasmaDensity_nonnegative w)
    (plasmaDensity_integral_pos w hu hp.p_eq_two) p.1 hy

theorem ground_weightedGradientEnergy_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      ((lebesgue params.N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hnear := ground_weightedGradientEnergy_near_integrable hp w hu
  have hfar := ground_weightedGradientEnergy_far_integrable hp w hu
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := by
    apply disjoint_left.mpr
    intro y hy0 hy1
    exact (not_lt.mpr (mem_Ioc.mp hy0).2) (mem_Ioi.mp hy1)
  have hU : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (hy | hy)
      · exact hy.1
      · exact zero_lt_one.trans hy
    · intro hy
      by_cases hy1 : y ≤ 1
      · exact Or.inl ⟨hy, hy1⟩
      · exact Or.inr (lt_of_not_ge hy1)
  have hmeasure : volume.restrict (Ioc (0 : ℝ) 1) + volume.restrict (Ioi (1 : ℝ)) =
      volume.restrict (Ioi (0 : ℝ)) := by
    rw [← Measure.restrict_union hd measurableSet_Ioi, hU]
  have hsum := hnear.add_measure hfar
  rw [← Measure.prod_add, hmeasure] at hsum
  exact hsum

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary OriginalPositiveInverse

def centerMatchingAmplitude (params : Parameters) (u v : Profile params.N) : ℝ :=
  (potential params v 0 - 1) / (potential params u 0 - 1)

def centerMatchingDilation (params : Parameters) (u v : Profile params.N) : ℝ :=
  centerMatchingAmplitude params u v ^ ((plasmaExponent params.q - 1) / params.alpha)

def plasmaComparisonExtension {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  (lambda * rieszExtension alpha rho (mu • x) (mu * y) -
    rieszExtension alpha sigma x y) + (1 - lambda)

def weightedComparisonGradientEnergy {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (p : Space N × ℝ) : ℝ :=
  p.2 ^ (1 - alpha) *
    (‖fderiv ℝ (fun x : Space N => plasmaComparisonExtension alpha rho sigma lambda mu x p.2) p.1‖ ^ 2 +
      ‖deriv (fun y : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu p.1 y) p.2‖ ^ 2)

theorem centerMatchingAmplitude_pos {params : Parameters} (hp : OriginalSlice params)
    {u v : Profile params.N} (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    0 < centerMatchingAmplitude params u v := by
  have hu0 : 1 < potential params u 0 :=
    (ground_potential_gt_one_iff w hu hp.p_eq_two 0).2
      (by simpa only [norm_zero] using (ground_support_p_eq_two w hu hp.p_eq_two).1)
  have hv0 : 1 < potential params v 0 :=
    (ground_potential_gt_one_iff z hv hp.p_eq_two 0).2
      (by simpa only [norm_zero] using (ground_support_p_eq_two z hv hp.p_eq_two).1)
  exact div_pos (sub_pos.mpr hv0) (sub_pos.mpr hu0)

theorem centerMatchingDilation_pos {params : Parameters} (hp : OriginalSlice params)
    {u v : Profile params.N} (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    0 < centerMatchingDilation params u v :=
  Real.rpow_pos_of_pos (centerMatchingAmplitude_pos hp w z hu hv) _

private theorem generic_comparison_hasFDerivAt {N : ℕ} {f g : Space N → ℝ}
    {L M : Space N →L[ℝ] ℝ} {lambda mu c : ℝ} {x : Space N}
    (hf : HasFDerivAt f L (mu • x)) (hg : HasFDerivAt g M x) :
    HasFDerivAt (fun v : Space N => lambda * f (mu • v) - g v + c)
      ((lambda * mu) • L - M) x := by
  have hshift : Tendsto (fun v : Space N => mu • v) (𝓝 x) (𝓝 (mu • x)) :=
    (continuous_const_smul (T := Space N) mu).tendsto x
  have hrem : (fun v : Space N =>
      f (mu • v) - f (mu • x) - L (mu • v - mu • x)) =o[ℝ; 𝓝 x]
        (fun v : Space N => mu • v - mu • x) :=
    hf.isLittleOTVS.comp_tendsto hshift
  have hlinear := (mu • ContinuousLinearMap.id ℝ (Space N)).isBigOTVS_comp
    (f := fun v : Space N => v - x) (l := 𝓝 x)
  have hlinear' : (fun v : Space N => mu • v - mu • x) =O[ℝ; 𝓝 x]
      (fun v : Space N => v - x) :=
    hlinear.congr_left fun v => by
      simp only [Function.comp_def, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
      exact smul_sub mu v x
  have hrem1 := hrem.trans_isBigOTVS hlinear'
  have houtput := (lambda • ContinuousLinearMap.id ℝ ℝ).isBigOTVS_comp
    (f := fun v : Space N => f (mu • v) - f (mu • x) - L (mu • v - mu • x))
    (l := 𝓝 x)
  have hscaled := houtput.trans_isLittleOTVS hrem1
  have hcombined := hscaled.add hg.isLittleOTVS.neg_left
  apply HasFDerivAt.of_isLittleOTVS
  exact hcombined.congr_left fun v => by
    simp only [Function.comp_def, Pi.add_apply, Pi.neg_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul]
    rw [show mu • v - mu • x = mu • (v - x) from (smul_sub mu v x).symm,
      map_smul]
    simp only [smul_eq_mul]
    ring

theorem plasmaComparisonExtension_fderiv_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (lambda : ℝ) {mu : ℝ} (hmu : 0 < mu) (x : Space N) {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun v : Space N => plasmaComparisonExtension alpha rho sigma lambda mu v y) x =
      (lambda * mu) • fderiv ℝ (fun v : Space N => rieszExtension alpha rho v (mu * y)) (mu • x) -
        fderiv ℝ (fun v : Space N => rieszExtension alpha sigma v y) x := by
  have h1 := rieszExtension_hasFDerivAt_spatial ha haN hrho (mu • x) (mul_pos hmu hy)
  have h2 := rieszExtension_hasFDerivAt_spatial ha haN hsigma x hy
  have h := generic_comparison_hasFDerivAt (lambda := lambda) (c := 1 - lambda) h1 h2
  change fderiv ℝ (fun v : Space N =>
    lambda * rieszExtension alpha rho (mu • v) (mu * y) - rieszExtension alpha sigma v y +
      (1 - lambda)) x = _
  rw [h.fderiv, h1.fderiv, h2.fderiv]

theorem plasmaComparisonExtension_deriv_height {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (lambda : ℝ) {mu : ℝ} (hmu : 0 < mu) (x : Space N) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu x t) y =
      (lambda * mu) * deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y) -
        deriv (fun t : ℝ => rieszExtension alpha sigma x t) y := by
  have h1 := (rieszExtension_hasDerivAt_height ha haN hrho (mu • x) (mul_pos hmu hy)).2
  have h2 := (rieszExtension_hasDerivAt_height ha haN hsigma x hy).2
  have hinner := (hasDerivAt_id y).const_mul mu
  have h := (((h1.comp y hinner).const_mul lambda).sub h2).add_const (1 - lambda)
  have hfunction : (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu x t) =
      (fun t : ℝ => lambda * rieszExtension alpha rho (mu • x) (mu * t) -
        rieszExtension alpha sigma x t + (1 - lambda)) := by
    funext t
    rfl
  rw [hfunction]
  calc
    _ = lambda *
        ((∫ z, extendedRieszHeightDerivative N alpha (mu • x - z) (mu * y) *
          rho z ∂lebesgue N) * (mu * 1)) -
      (∫ z, extendedRieszHeightDerivative N alpha (x - z) y * sigma z ∂lebesgue N) := by
        convert h.deriv using 1 <;> rfl
    _ = _ := by
      rw [h1.deriv, h2.deriv]
      ring

theorem positive_height_integrable_comp_dilation {N : ℕ}
    {F : Space N × ℝ → ℝ}
    (hF : Integrable F ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))))
    {mu : ℝ} (hmu : 0 < mu) :
    Integrable (fun p : Space N × ℝ => F (mu • p.1, mu * p.2))
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let S : Set (Space N × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hmeasure : ((lebesgue N).prod volume).restrict S =
      (lebesgue N).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hFI : IntegrableOn F S ((lebesgue N).prod volume) := by
    change Integrable F (((lebesgue N).prod volume).restrict S)
    rwa [hmeasure]
  have hfull : Integrable (S.indicator F) ((lebesgue N).prod volume) :=
    hFI.integrable_indicator hS
  have hscaled := hfull.comp_smul hmu.ne'
  have heq : (fun p : Space N × ℝ => S.indicator F (mu • p)) =
      S.indicator (fun p : Space N × ℝ => F (mu • p.1, mu * p.2)) := by
    funext p
    by_cases hp : 0 < p.2
    · have hmp : 0 < mu * p.2 := mul_pos hmu hp
      simp only [S, indicator, mem_prod, mem_univ, mem_Ioi, true_and,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hp, hmp, if_true]
      congr 1
    · have hmp : ¬ 0 < mu * p.2 := not_lt.mpr
        (mul_nonpos_of_nonneg_of_nonpos hmu.le (le_of_not_gt hp))
      simp only [S, indicator, mem_prod, mem_univ, mem_Ioi, true_and,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hp, hmp, if_false]
  rw [heq] at hscaled
  have hresult := (integrable_indicator_iff hS).1 hscaled
  change Integrable _ (((lebesgue N).prod volume).restrict S) at hresult
  rwa [hmeasure] at hresult

private theorem comparison_gradient_rows_stronglyMeasurable {N : ℕ} (alpha : ℝ)
    {rho : Profile N} (hrho : Continuous rho) :
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N) ∧
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hx : Measurable (fun p : (Space N × ℝ) × Space N => p.1.1 - p.2) :=
    measurable_fst.fst.sub measurable_snd
  have hy : Measurable (fun p : (Space N × ℝ) × Space N => p.1.2) :=
    measurable_fst.snd
  have hB : Measurable (fun p : (Space N × ℝ) × Space N =>
      ‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) :=
    (hx.norm.pow_const (2 : ℕ)).add (hy.pow_const (2 : ℕ))
  have hR : Measurable (fun p : (Space N × ℝ) × Space N => rho p.2) :=
    hrho.measurable.comp measurable_snd
  have hscale : Measurable (fun p : (Space N × ℝ) × Space N =>
      rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) :=
    measurable_const.mul (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))
  have hinner : Measurable (fun p : (Space N × ℝ) × Space N =>
      innerSL ℝ (p.1.1 - p.2)) :=
    (innerSL ℝ).continuous.measurable.comp hx
  have hG : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      rho p.2 • extendedRieszSpatialGradient N alpha (p.1.1 - p.2) p.1.2) := by
    convert (hR.smul (hscale.smul hinner)).stronglyMeasurable using 1 <;> rfl
  have hD : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      extendedRieszHeightDerivative N alpha (p.1.1 - p.2) p.1.2 * rho p.2) := by
    convert (((measurable_const.mul hy).mul
      (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))).mul hR).stronglyMeasurable using 1 <;> rfl
  exact ⟨hG.integral_prod_right', hD.integral_prod_right'⟩

private theorem weightedComparisonGradientEnergy_aestronglyMeasurable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (hrhoC : Continuous rho) (hsigmaC : Continuous sigma)
    (lambda : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    AEStronglyMeasurable (weightedComparisonGradientEnergy alpha rho sigma lambda mu)
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨hG1, hD1⟩ := comparison_gradient_rows_stronglyMeasurable alpha hrhoC
  obtain ⟨hG2, hD2⟩ := comparison_gradient_rows_stronglyMeasurable alpha hsigmaC
  have hm : Measurable (fun p : Space N × ℝ => (mu • p.1, mu * p.2)) := by
    convert ((measurable_const : Measurable (fun _ : Space N × ℝ => mu)).smul
      (measurable_fst : Measurable (Prod.fst : Space N × ℝ → Space N))).prodMk
        ((measurable_const : Measurable (fun _ : Space N × ℝ => mu)).mul
          (measurable_snd : Measurable (Prod.snd : Space N × ℝ → ℝ))) using 1 <;> rfl
  have hG := ((hG1.comp_measurable hm).const_smul (lambda * mu)).sub hG2
  have hD : Measurable (fun p : Space N × ℝ =>
      (lambda * mu) * (∫ z, extendedRieszHeightDerivative N alpha (mu • p.1 - z) (mu * p.2) *
        rho z ∂lebesgue N) -
      (∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * sigma z ∂lebesgue N)) :=
    (measurable_const.mul (hD1.measurable.comp hm)).sub hD2.measurable
  have hJ := ((measurable_snd.pow_const (1 - alpha)).mul
    ((hG.norm.measurable.pow_const (2 : ℕ)).add (hD.norm.pow_const (2 : ℕ))))
  have hAE : ∀ᵐ p : Space N × ℝ ∂(lebesgue N).prod (volume.restrict (Ioi (0 : ℝ))),
      0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
  apply hJ.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [hAE] with p hp
  rw [weightedComparisonGradientEnergy,
    plasmaComparisonExtension_fderiv_spatial ha haN hrho hsigma lambda hmu p.1 hp,
    plasmaComparisonExtension_deriv_height ha haN hrho hsigma lambda hmu p.1 hp,
    rieszExtension_fderiv_spatial ha haN hrho (mu • p.1) (mul_pos hmu hp),
    rieszExtension_fderiv_spatial ha haN hsigma p.1 hp,
    rieszExtension_deriv_height ha haN hrho (mu • p.1) (mul_pos hmu hp),
    rieszExtension_deriv_height ha haN hsigma p.1 hp]
  rfl

private theorem weightedComparisonGradientEnergy_le {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (lambda : ℝ) {mu : ℝ} (hmu : 0 < mu) (x : Space N) {y : ℝ} (hy : 0 < y) :
    weightedComparisonGradientEnergy alpha rho sigma lambda mu (x, y) ≤
      (2 * (lambda * mu) ^ 2 * mu ^ (alpha - 1)) *
        weightedGradientEnergyDensity alpha rho (mu • x, mu * y) +
      2 * weightedGradientEnergyDensity alpha sigma (x, y) := by
  let G1 := fderiv ℝ (fun v : Space N => rieszExtension alpha rho v (mu * y)) (mu • x)
  let G2 := fderiv ℝ (fun v : Space N => rieszExtension alpha sigma v y) x
  let D1 := deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)
  let D2 := deriv (fun t : ℝ => rieszExtension alpha sigma x t) y
  have hG : ‖(lambda * mu) • G1 - G2‖ ≤ ‖lambda * mu‖ * ‖G1‖ + ‖G2‖ := by
    simpa only [norm_smul] using norm_sub_le ((lambda * mu) • G1) G2
  have hD : ‖(lambda * mu) * D1 - D2‖ ≤ ‖lambda * mu‖ * ‖D1‖ + ‖D2‖ := by
    simpa only [norm_mul] using norm_sub_le ((lambda * mu) * D1) D2
  have hG2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
  have hD2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  have hsum : ‖(lambda * mu) • G1 - G2‖ ^ 2 + ‖(lambda * mu) * D1 - D2‖ ^ 2 ≤
      2 * (lambda * mu) ^ 2 * (‖G1‖ ^ 2 + ‖D1‖ ^ 2) + 2 * (‖G2‖ ^ 2 + ‖D2‖ ^ 2) := by
    have hnorm : ‖lambda * mu‖ ^ 2 = (lambda * mu) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (‖lambda * mu‖ * ‖G1‖ - ‖G2‖),
      sq_nonneg (‖lambda * mu‖ * ‖D1‖ - ‖D2‖)]
  have hweight : mu ^ (alpha - 1) * (mu * y) ^ (1 - alpha) = y ^ (1 - alpha) := by
    rw [Real.mul_rpow hmu.le hy.le, ← mul_assoc, ← Real.rpow_add hmu]
    rw [show alpha - 1 + (1 - alpha) = 0 by ring, Real.rpow_zero, one_mul]
  rw [weightedComparisonGradientEnergy,
    plasmaComparisonExtension_fderiv_spatial ha haN hrho hsigma lambda hmu x hy,
    plasmaComparisonExtension_deriv_height ha haN hrho hsigma lambda hmu x hy]
  have hweighted := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hy.le (1 - alpha))
  refine hweighted.trans_eq ?_
  dsimp only [weightedGradientEnergyDensity]
  rw [show 2 * (lambda * mu) ^ 2 * mu ^ (alpha - 1) *
      ((mu * y) ^ (1 - alpha) * (‖G1‖ ^ 2 + ‖D1‖ ^ 2)) =
      2 * (lambda * mu) ^ 2 * y ^ (1 - alpha) * (‖G1‖ ^ 2 + ‖D1‖ ^ 2) by
        calc
          _ = 2 * (lambda * mu) ^ 2 *
              (mu ^ (alpha - 1) * (mu * y) ^ (1 - alpha)) * (‖G1‖ ^ 2 + ‖D1‖ ^ 2) := by ring
          _ = _ := by rw [hweight]]
  ring

theorem ground_centerMatchingComparison_gradientEnergy_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    Integrable
      (weightedComparisonGradientEnergy params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v))
      ((lebesgue params.N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_weightedGradientEnergy_integrable hp w hu
  have h2 := ground_weightedGradientEnergy_integrable hp z hv
  have hscaled := positive_height_integrable_comp_dilation h1 hmu
  have hmajorant := (hscaled.const_mul (2 * (lambda * mu) ^ 2 * mu ^ (params.alpha - 1))).add
    (h2.const_mul 2)
  have hmeas := weightedComparisonGradientEnergy_aestronglyMeasurable
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
    (plasmaDensity_continuous w hu hp.p_eq_two) (plasmaDensity_continuous z hv hp.p_eq_two)
    lambda hmu
  apply hmajorant.mono' hmeas
  have hAE : ∀ᵐ p : Space params.N × ℝ ∂(lebesgue params.N).prod (volume.restrict (Ioi (0 : ℝ))),
      0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hAE] with p hpY
  have hnonneg : 0 ≤ weightedComparisonGradientEnergy params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z) lambda mu p :=
    mul_nonneg (Real.rpow_nonneg hpY.le _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [Real.norm_of_nonneg hnonneg]
  exact weightedComparisonGradientEnergy_le hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
    lambda hmu p.1 hpY

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary HalfspacePolarization

theorem plasmaDensity_same_norm {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x z : Space params.N} (hxz : ‖x‖ = ‖z‖) :
    plasmaDensity (params := params) w x = plasmaDensity (params := params) w z := by
  change (OriginalPositiveInverse.quadraticGroundRepresentative (params := params) w x) ^ 2 =
    (OriginalPositiveInverse.quadraticGroundRepresentative (params := params) w z) ^ 2
  rw [TfcTf000.P2Mass.quadraticGroundRepresentative_same_norm hu hp2 w hxz]

theorem plasmaDensity_neg {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    plasmaDensity (params := params) w (-x) = plasmaDensity (params := params) w x :=
  plasmaDensity_same_norm w hu hp2 (norm_neg x)

private theorem extendedRieszKernel_reflection_left {N : ℕ} (alpha : ℝ)
    (n : Space N) (t : ℝ) (x z : Space N) (y : ℝ) :
    extendedRieszKernel N alpha (reflection n t x - z) y =
      extendedRieszKernel N alpha (x - reflection n t z) y := by
  have h := reflection_sub_norm n t x (reflection n t z)
  rw [reflection_involutive n t z] at h
  unfold extendedRieszKernel
  rw [h]

private theorem rieszExtension_reflection_finite {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (n : Space N)
    (hsym : ∀ z, rho (reflection n 0 z) = rho z) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszKernel N alpha (x - z) y * rho z) (lebesgue N) ∧
      rieszExtension alpha rho x y = rieszExtension alpha rho (reflection n 0 x) y := by
  refine ⟨rieszExtension_row_integrable ha haN hrho x hy, ?_⟩
  let f : Profile N := fun z => extendedRieszKernel N alpha (x - z) y * rho z
  calc
    rieszExtension alpha rho x y = ∫ z, f (reflection n 0 z) ∂lebesgue N :=
      ((reflection_measurePreserving n 0).integral_comp
        (reflection_measurableEmbedding n 0) f).symm
    _ = ∫ z, extendedRieszKernel N alpha (reflection n 0 x - z) y * rho z ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only [f]
        rw [← extendedRieszKernel_reflection_left, hsym z]
    _ = rieszExtension alpha rho (reflection n 0 x) y := rfl

theorem ground_rieszExtension_same_norm {params : Parameters} (hp : OriginalSlice params)
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    {x z : Space params.N} (hxz : ‖x‖ = ‖z‖) {y : ℝ} (hy : 0 < y) :
    rieszExtension params.alpha (plasmaDensity (params := params) w) x y =
      rieszExtension params.alpha (plasmaDensity (params := params) w) z y := by
  by_cases heq : x = z
  · rw [heq]
  obtain ⟨n, _, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm
    (a := (0 : Space params.N)) heq (by simpa only [sub_zero] using hxz)
  simp only [inner_zero_right] at hswap
  have hsym (v : Space params.N) :
      plasmaDensity (params := params) w (reflection n 0 v) = plasmaDensity (params := params) w v := by
    apply plasmaDensity_same_norm w hu hp.p_eq_two
    simpa only [reflection, zero_smul, sub_zero, add_zero] using (linearReflection n).norm_map v
  have h := (rieszExtension_reflection_finite hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two) n hsym x hy).2
  rwa [hswap] at h

private theorem extendedRieszSpatialGradient_neg (N : ℕ) (alpha : ℝ)
    (x : Space N) (y : ℝ) :
    extendedRieszSpatialGradient N alpha (-x) y = -extendedRieszSpatialGradient N alpha x y := by
  ext v
  simp only [extendedRieszSpatialGradient, norm_neg, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, innerSL_apply_apply, inner_neg_left, smul_eq_mul]
  ring

private theorem rieszExtension_fderiv_origin_of_even {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (heven : ∀ z, rho (-z) = rho z)
    {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun x : Space N => rieszExtension alpha rho x y) 0 = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let Q : Space N → (Space N →L[ℝ] ℝ) :=
    fun z => rho z • extendedRieszSpatialGradient N alpha (-z) y
  have hQI : Integrable Q (lebesgue N) := by
    simpa only [Q, zero_sub] using
      extendedRieszSpatialGradient_row_integrable ha haN hrho (0 : Space N) hy
  have hneg (z : Space N) : Q (-z) = -Q z := by
    dsimp only [Q]
    rw [heven z, neg_neg, extendedRieszSpatialGradient_neg, smul_neg, neg_neg]
  have hsum : (fun z : Space N => Q z + Q (-z)) = fun _ : Space N => 0 := by
    funext z
    rw [hneg z, add_neg_cancel]
  have hcancel : (∫ z, Q z ∂lebesgue N) + (∫ z, Q (-z) ∂lebesgue N) = 0 := by
    rw [← integral_add hQI hQI.comp_neg, hsum, integral_zero]
  rw [integral_neg_eq_self Q (lebesgue N)] at hcancel
  have htwice : (2 : ℝ) • (∫ z, Q z ∂lebesgue N) = 0 := by
    simpa only [two_smul ℝ] using hcancel
  have hzero : (∫ z, Q z ∂lebesgue N) = 0 :=
    (eq_zero_or_eq_zero_of_smul_eq_zero htwice).resolve_left (by norm_num)
  calc
    fderiv ℝ (fun x : Space N => rieszExtension alpha rho x y) 0 = ∫ z, Q z ∂lebesgue N := by
      rw [rieszExtension_fderiv_spatial ha haN hrho (0 : Space N) hy]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp only [Q, zero_sub]
    _ = 0 := hzero

theorem ground_rieszExtension_hasFDerivAt_origin {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun x : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) x y)
      (0 : Space params.N →L[ℝ] ℝ) 0 := by
  have hrho := plasmaDensity_integrable w hu hp.p_eq_two
  have h := rieszExtension_hasFDerivAt_spatial hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N hrho (0 : Space params.N) hy
  have hzero := rieszExtension_fderiv_origin_of_even hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N hrho (plasmaDensity_neg w hu hp.p_eq_two) hy
  exact h.congr_fderiv (h.fderiv.symm.trans hzero)

theorem ground_rieszExtension_hasDerivAt_ray_origin {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (theta : Space params.N)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun r : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (r • theta) y) 0 0 := by
  have hline : HasDerivAt (fun r : ℝ => r • theta) theta 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).smul_const theta
    simpa only [one_smul] using h
  have h := (ground_rieszExtension_hasFDerivAt_origin hp w hu hy).comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp only [zero_smul])
  simpa only [Function.comp_def, ContinuousLinearMap.zero_apply] using h

theorem ground_centerMatchingComparison_same_norm {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {x t : Space params.N} (hxt : ‖x‖ = ‖t‖) {y : ℝ} (hy : 0 < y) :
    plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) x y =
    plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) t y := by
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hscaled : ‖mu • x‖ = ‖mu • t‖ := by rw [norm_smul, norm_smul, hxt]
  have h1 := ground_rieszExtension_same_norm hp w hu hscaled (mul_pos hmu hy)
  have h2 := ground_rieszExtension_same_norm hp z hv hxt hy
  unfold plasmaComparisonExtension
  rw [h1, h2]

theorem ground_centerMatchingComparison_fderiv_origin {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun x : Space params.N =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) x y) 0 = 0 := by
  have hmu := centerMatchingDilation_pos hp w z hu hv
  rw [plasmaComparisonExtension_fderiv_spatial hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two)
    (plasmaDensity_integrable z hv hp.p_eq_two) (centerMatchingAmplitude params u v) hmu
      (0 : Space params.N) hy,
    smul_zero, (ground_rieszExtension_hasFDerivAt_origin hp w hu (mul_pos hmu hy)).fderiv,
    (ground_rieszExtension_hasFDerivAt_origin hp z hv hy).fderiv, smul_zero, sub_zero]

theorem ground_centerMatchingComparison_deriv_ray_origin {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : Space params.N)
    {y : ℝ} (hy : 0 < y) :
    deriv (fun r : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) (r • theta) y) 0 = 0 := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rieszExtension_hasDerivAt_ray_origin hp w hu (mu • theta) (mul_pos hmu hy)
  have h2 := ground_rieszExtension_hasDerivAt_ray_origin hp z hv theta hy
  have h := ((h1.const_mul lambda).sub h2).add_const (1 - lambda)
  have heq : (fun r : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) lambda mu (r • theta) y) =
      (fun r : ℝ => lambda *
        rieszExtension params.alpha (plasmaDensity (params := params) w) (r • (mu • theta)) (mu * y) -
        rieszExtension params.alpha (plasmaDensity (params := params) z) (r • theta) y + (1 - lambda)) := by
    funext r
    unfold plasmaComparisonExtension
    rw [smul_comm mu r theta]
  rw [heq]
  calc
    _ = lambda * 0 - 0 := by convert h.deriv using 1 <;> rfl
    _ = 0 := by ring

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

private theorem density_convolution_continuous {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {g : Space N → F} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    Continuous (fun x : Space N => ∫ z, rho z • g (x - z) ∂lebesgue N) := by
  have hm (x : Space N) :
      AEStronglyMeasurable (fun z : Space N => rho z • g (x - z)) (lebesgue N) := by
    have hshift : Continuous (fun z : Space N => x - z) := continuous_const.sub continuous_id
    exact hrho.aestronglyMeasurable.smul (hg.comp hshift).aestronglyMeasurable
  have hb (x : Space N) : ∀ᵐ z ∂lebesgue N,
      ‖rho z • g (x - z)‖ ≤ C * ‖rho z‖ := by
    apply Eventually.of_forall
    intro z
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hC (x - z)) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hc : ∀ᵐ z ∂lebesgue N, Continuous (fun x : Space N => rho z • g (x - z)) := by
    apply Eventually.of_forall
    intro z
    exact continuous_const.smul (hg.comp (continuous_id.sub continuous_const))
  exact continuous_of_dominated hm hb (hrho.norm.const_mul C) hc

theorem rieszExtension_contDiff_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 2 (fun x : Space N => rieszExtension alpha rho x y) := by

  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  let H : Space N → (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) := fun x =>
    ∫ z, rho z • extendedRieszSpatialHessian N alpha (x - z) y ∂lebesgue N
  have hH : Continuous H := density_convolution_continuous
    (F := Space N →L[ℝ] (Space N →L[ℝ] ℝ))
    (g := fun z : Space N => extendedRieszSpatialHessian N alpha z y) hrho
    (extendedRieszSpatialHessian_continuous N alpha hy)
    (fun z => extendedRieszSpatialHessian_uniform_norm_bound ha haN z hy)
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (fun x : Space N => rieszExtension alpha rho x y)) := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    refine ⟨H, hH, ?_⟩
    intro x
    exact rieszExtension_fderiv_hasFDerivAt_spatial ha haN hrho x hy
  apply (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨fderiv ℝ (fun x : Space N => rieszExtension alpha rho x y), hC1, ?_⟩
  intro x
  exact (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).differentiableAt.hasFDerivAt

theorem rieszExtension_contDiff_ray {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (theta : Space N) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 2 (fun r : ℝ => rieszExtension alpha rho (r • theta) y) := by
  have hline : ContDiff ℝ 2 (fun r : ℝ => r • theta) := contDiff_id.smul_const theta
  exact (rieszExtension_contDiff_spatial ha haN hrho hy).comp hline

theorem ground_rieszExtension_contDiff_spatial {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : RadialBoundary.WeakRadialWitness u) (hu : IsGroundState params u)
    {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 2 (fun x : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) x y) :=
  rieszExtension_contDiff_spatial hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) hy

theorem ground_rieszExtension_contDiff_ray {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : RadialBoundary.WeakRadialWitness u) (hu : IsGroundState params u)
    (theta : Space params.N) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 2 (fun r : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (r • theta) y) :=
  rieszExtension_contDiff_ray hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) theta hy

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

theorem rieszExtension_deriv_hasDerivAt_height {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z)
      (lebesgue N) ∧
    HasDerivAt (deriv (fun t : ℝ => rieszExtension alpha rho x t))
      (∫ z, extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z ∂lebesgue N) y := by
  let a : ℝ := y / 2
  let b : ℝ := y + 1
  let B : ℝ := extendedRieszSecondBound N alpha a
  let F : ℝ → Space N → ℝ := fun t z => extendedRieszHeightDerivative N alpha (x - z) t * rho z
  let F' : ℝ → Space N → ℝ := fun t z =>
    extendedRieszHeightSecondDerivative N alpha (x - z) t * rho z
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hya : a < y := by dsimp [a]; linarith
  have hyb : y < b := by dsimp [b]; linarith
  have hs : Ioo a b ∈ 𝓝 y := Ioo_mem_nhds hya hyb
  have hFmeas : ∀ᶠ t : ℝ in 𝓝 y, AEStronglyMeasurable (F t) (lebesgue N) := by
    filter_upwards [hs] with t ht
    exact (rieszExtension_hasDerivAt_height ha haN hrho x (ha0.trans ht.1)).1.aestronglyMeasurable
  have hFI : Integrable (F y) (lebesgue N) :=
    (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
  have hF'meas : AEStronglyMeasurable (F' y) (lebesgue N) :=
    (extendedRieszHeightSecondDerivative_continuous_row N alpha x hy).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂lebesgue N, ∀ t ∈ Ioo a b, ‖F' t z‖ ≤ B * ‖rho z‖ := by
    apply Eventually.of_forall
    intro z t ht
    change ‖extendedRieszHeightSecondDerivative N alpha (x - z) t * rho z‖ ≤ B * ‖rho z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (extendedRieszHeightSecondDerivative_uniform_norm_bound ha haN ha0 ht.1.le (x - z))
      (norm_nonneg _)
  have hBI : Integrable (fun z => B * ‖rho z‖) (lebesgue N) := hrho.norm.const_mul B
  have hdiff : ∀ᵐ z ∂lebesgue N, ∀ t ∈ Ioo a b,
      HasDerivAt (fun r : ℝ => F r z) (F' t z) t := by
    apply Eventually.of_forall
    intro z t ht
    have h := (extendedRieszHeightDerivative_hasDerivAt N alpha (x - z) (ha0.trans ht.1)).mul_const
      (rho z)
    change HasDerivAt (fun r : ℝ => extendedRieszHeightDerivative N alpha (x - z) r * rho z)
      (extendedRieszHeightSecondDerivative N alpha (x - z) t * rho z) t at h
    exact h
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFmeas hFI hF'meas hbound hBI hdiff
  refine ⟨h.1, ?_⟩
  apply h.2.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  exact rieszExtension_deriv_height ha haN hrho x (mem_Ioi.mp ht)

theorem extendedRieszHeightSecondDerivative_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z)
      (lebesgue N) :=
  (rieszExtension_deriv_hasDerivAt_height ha haN hrho x hy).1

theorem rieszExtension_second_deriv_height {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun t : ℝ => rieszExtension alpha rho x t)) y =
      ∫ z, extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z ∂lebesgue N :=
  (rieszExtension_deriv_hasDerivAt_height ha haN hrho x hy).2.deriv

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem rieszExtension_weighted_PDE {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Δ (fun w : Space N => rieszExtension alpha rho w y) x +
      deriv (deriv (fun t : ℝ => rieszExtension alpha rho x t)) y +
      (1 - alpha) / y * deriv (fun t : ℝ => rieszExtension alpha rho x t) y = 0 := by
  have hL := rieszExtension_laplacian_spatial ha haN hrho x hy
  have h2 := extendedRieszHeightSecondDerivative_row_integrable ha haN hrho x hy
  have h1 := (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
  have h3 := h1.const_mul ((1 - alpha) / y)
  have h12 : Integrable (fun z : Space N =>
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z +
      extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z) (lebesgue N) := by
    convert hL.1.add h2 using 1 <;> rfl
  rw [hL.2, rieszExtension_second_deriv_height ha haN hrho x hy,
    rieszExtension_deriv_height ha haN hrho x hy]
  rw [← integral_const_mul, ← integral_add hL.1 h2, ← integral_add h12 h3]
  have he : (fun z : Space N =>
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z +
      extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z +
      (1 - alpha) / y * (extendedRieszHeightDerivative N alpha (x - z) y * rho z)) =
      fun _ : Space N => (0 : ℝ) := by
    funext z
    have hk := extendedRieszKernel_weighted_PDE N alpha (x - z) hy
    rw [extendedRieszKernel_second_deriv_height N alpha (x - z) hy,
      extendedRieszKernel_deriv_height N alpha (x - z) hy] at hk
    calc
      _ = (Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) +
        extendedRieszHeightSecondDerivative N alpha (x - z) y +
        (1 - alpha) / y * extendedRieszHeightDerivative N alpha (x - z) y) * rho z := by ring
      _ = 0 := by rw [hk, zero_mul]
  rw [he]
  simp

theorem ground_rieszExtension_weighted_PDE {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (x : Space params.N) {y : ℝ} (hy : 0 < y) :
    Δ (fun z : Space params.N => rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x +
      deriv (deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t)) y +
      (1 - params.alpha) / y *
        deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y = 0 :=
  rieszExtension_weighted_PDE hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) x hy

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic TfcTf000.NewtonAngular TfcTf000.NewtonShellHarmonic

private def radialGradient (N : ℕ) (w : ℝ → ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  deriv w ‖x‖ • normPowerGradient N 1 x

private def radialHessian (N : ℕ) (w : ℝ → ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  deriv w ‖x‖ • normPowerHessian N 1 x +
    (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x).smulRight (normPowerGradient N 1 x)

private theorem norm_hasFDerivAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖) (normPowerGradient N 1 x) x := by
  simpa only [Real.rpow_one] using (normPower_hasFDerivAt (p := 1) hx)

private theorem radial_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : DifferentiableAt ℝ w ‖x‖) :
    HasFDerivAt (fun y : Space N => w ‖y‖) (radialGradient N w x) x := by
  simpa only [Function.comp_def, radialGradient] using
    (hw.hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx))

private theorem radial_fderiv_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => w ‖y‖)) (radialHessian N w x) x := by
  have hwd : ContDiffAt ℝ 1 (deriv w) ‖x‖ := hw.derivWithin (by norm_num)
  have ha : HasFDerivAt (fun y : Space N => deriv w ‖y‖)
      (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x) x := by
    simpa only [Function.comp_def] using
      (hwd.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx)
  have h := ha.smul (normPowerGradient_hasFDerivAt (p := 1) hx)
  change HasFDerivAt (radialGradient N w) (radialHessian N w x) x at h
  apply h.congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  have hnormcont : ContinuousAt (fun y : Space N => ‖y‖) x := continuous_norm.continuousAt
  have hwnear : ∀ᶠ y : Space N in 𝓝 x, ContDiffAt ℝ 2 w ‖y‖ :=
    hnormcont.eventually (hw.eventually (by simp))
  filter_upwards [hne, hwnear] with y hy hwy
  exact (radial_hasFDerivAt hy (hwy.differentiableAt two_ne_zero)).fderiv

private theorem radial_laplacian {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    Δ (fun y : Space N => w ‖y‖) x =
      deriv (deriv w) ‖x‖ + ((N : ℝ) - 1) / ‖x‖ * deriv w ‖x‖ := by
  classical
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hG : ∀ v : Space N, normPowerGradient N 1 x v = ‖x‖⁻¹ * ⟪x, v⟫ := by
    intro v
    change (1 * ‖x‖ ^ ((1 : ℝ) - 2)) * ⟪x, v⟫ = _
    simp only [one_mul, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  have htraceG : (∑ i : Fin N, (normPowerGradient N 1 x (b i)) ^ 2) = (1 : ℝ) := by
    simp only [hG, mul_pow]
    rw [← Finset.mul_sum, b.sum_sq_inner_left, ← mul_pow, inv_mul_cancel₀ hnorm]
    norm_num
  have htraceH : (∑ i : Fin N, normPowerHessian N 1 x (b i) (b i)) =
      ((N : ℝ) - 1) * ‖x‖⁻¹ := by
    have h := laplacian_normPower (p := 1) hx
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b] at h
    simp only [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt (p := 1) hx).fderiv,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    simpa only [one_mul, show (1 : ℝ) + (N : ℝ) - 2 = (N : ℝ) - 1 by ring,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using h
  have hdiag : ∀ i : Fin N, radialHessian N w x (b i) (b i) =
      deriv w ‖x‖ * normPowerHessian N 1 x (b i) (b i) +
        deriv (deriv w) ‖x‖ * (normPowerGradient N 1 x (b i)) ^ 2 := by
    intro i
    simp only [radialHessian, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, (radial_fderiv_hasFDerivAt hx hw).fderiv,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htraceH, htraceG]
  simp only [div_eq_mul_inv, mul_one]
  ring

theorem radial_laplacian_of_c2 {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    Δ (fun y : Space N => w ‖y‖) x =
      deriv (deriv w) ‖x‖ + ((N : ℝ) - 1) / ‖x‖ * deriv w ‖x‖ :=
  radial_laplacian hx hw

private theorem laplacian_of_actual_unit_ray {N : ℕ} {F : Space N → ℝ}
    (theta : UnitSphere N) {r : ℝ} (hr : 0 < r)
    (hsym : ∀ x : Space N, F x = F (‖x‖ • theta.1))
    (hC2 : ContDiff ℝ 2 (fun t : ℝ => F (t • theta.1))) :
    Δ F (r • theta.1) =
      deriv (deriv (fun t : ℝ => F (t • theta.1))) r +
        ((N : ℝ) - 1) / r * deriv (fun t : ℝ => F (t • theta.1)) r := by
  have hn : ‖r • theta.1‖ = r := norm_positive_smul_sphere theta hr
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  have hw : ContDiffAt ℝ 2 (fun t : ℝ => F (t • theta.1)) ‖r • theta.1‖ :=
    hC2.contDiffAt
  have heq : F = fun x : Space N => (fun t : ℝ => F (t • theta.1)) ‖x‖ :=
    funext hsym
  calc
    Δ F (r • theta.1) =
        Δ (fun x : Space N => (fun t : ℝ => F (t • theta.1)) ‖x‖) (r • theta.1) := by
      exact congrArg (fun f : Space N → ℝ => Δ f (r • theta.1)) heq
    _ = _ := by rw [radial_laplacian hx hw, hn]

theorem ground_rieszExtension_radial_laplacian {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : RadialBoundary.WeakRadialWitness u) (hu : IsGroundState params u)
    (theta : UnitSphere params.N) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    Δ (fun x : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) x y) (r • theta.1) =
      deriv (deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta.1) y)) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta.1) y) r := by
  apply laplacian_of_actual_unit_ray theta hr
  · intro x
    apply ground_rieszExtension_same_norm hp w hu (y := y) (hy := hy)
    have htheta : ‖theta.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
    simp only [norm_smul, Real.norm_eq_abs, abs_norm, htheta, mul_one]
  · exact ground_rieszExtension_contDiff_ray hp w hu theta.1 hy

theorem ground_rieszExtension_radial_weighted_PDE {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : RadialBoundary.WeakRadialWitness u) (hu : IsGroundState params u)
    (theta : UnitSphere params.N) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    deriv (deriv (fun t : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta.1) y)) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta.1) y) r +
      deriv (deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (r • theta.1) t)) y +
      (1 - params.alpha) / y * deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (r • theta.1) t) y = 0 := by
  have h := ground_rieszExtension_weighted_PDE hp w hu (r • theta.1) hy
  rw [ground_rieszExtension_radial_laplacian hp w hu theta hr hy] at h
  exact h

end TfcTf000.P2Fractional
end

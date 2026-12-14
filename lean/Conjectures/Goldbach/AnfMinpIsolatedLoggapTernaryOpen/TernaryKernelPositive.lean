import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryKernelConvolution
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryMajorKernel

namespace Goldbach.IsolatedLoggap

open MeasureTheory Set Filter IsolatedGoldbachFourier IsolatedGoldbach.TernaryMajor
open scoped Convolution FourierTransform Topology

private noncomputable def pulseC (x : ℝ) : ℂ := (sqrtPulse x : ℂ)

private theorem pulseC_integrable : Integrable pulseC :=
  Integrable.iff_ofReal.mp sqrtPulse_integrable

private theorem fourier_pulseC (t : ℝ) : 𝓕 pulseC (-t) = normalizedKernel t := by
  rw [Real.fourier_eq', normalizedKernel, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  congr 1
  funext s
  by_cases hs : s ∈ Icc (0 : ℝ) 2
  · rw [indicator_of_mem hs, pulseC, sqrtPulse_eq_indicator, indicator_of_mem hs, phase, smul_eq_mul]
    rw [mul_comm]
    congr 2
    simp only [Real.inner_apply]
    push_cast
    ring
  · rw [indicator_of_notMem hs, pulseC, sqrtPulse_eq_indicator, indicator_of_notMem hs, Complex.ofReal_zero,
      smul_zero]

private noncomputable def pairC := pulseC ⋆[ContinuousLinearMap.mul ℂ ℂ] pulseC

private theorem pairC_eq (x : ℝ) : pairC x = (sqrtPulsePair x : ℂ) := by
  unfold pairC sqrtPulsePair pulseC
  simp only [convolution_mul, ← Complex.ofReal_mul, integral_complex_ofReal]

private noncomputable def tripleC := pulseC ⋆[ContinuousLinearMap.mul ℂ ℂ] pairC

private theorem tripleC_eq (x : ℝ) : tripleC x = (sqrtPulseTriple x : ℂ) := by
  unfold tripleC sqrtPulseTriple
  simp only [convolution_mul, pulseC, pairC_eq, ← Complex.ofReal_mul, integral_complex_ofReal]

private theorem fourier_tripleC (t : ℝ) : 𝓕 tripleC (-t) = normalizedKernel t ^ 3 := by
  unfold tripleC pairC
  rw [Real.fourier_mul_convolution_eq pulseC_integrable
    (pulseC_integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) pulseC_integrable),
    Real.fourier_mul_convolution_eq pulseC_integrable pulseC_integrable, fourier_pulseC]
  ring

private theorem fourier_tripleC_integrable : Integrable (𝓕 tripleC) := by
  have hk : Integrable (fun t => normalizedKernel t ^ 3) := by
    apply integrable_singularIntegrand.norm.mono'
    · exact (continuous_normalizedKernel.pow 3).aestronglyMeasurable
    · filter_upwards with t
      simp only [singularIntegrand, norm_mul, norm_phase, mul_one, le_refl]
  apply (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (Homeomorph.neg ℝ).measurableEmbedding |>.mp
  exact hk.congr (ae_of_all _ fun t => (fourier_tripleC t).symm)



theorem singular_integral_positive : 1/1152 ≤ (∫ t : ℝ, singularIntegrand t).re := by
  have hc : ContinuousAt tripleC (1 : ℝ) := by
    simp_rw [show tripleC = fun t => (sqrtPulseTriple t : ℂ) from funext tripleC_eq]
    exact (Complex.continuous_ofReal.comp sqrtPulseTriple_continuous).continuousAt
  have hi : Integrable tripleC := by
    simp_rw [show tripleC = fun t => (sqrtPulseTriple t : ℂ) from funext tripleC_eq]
    exact Integrable.iff_ofReal.mp sqrtPulseTriple_integrable
  have h := hi.fourierInv_fourier_eq fourier_tripleC_integrable hc
  rw [Real.fourierInv_eq', ← integral_neg_eq_self] at h
  have he : (fun t : ℝ => Complex.exp (↑(2 * Real.pi * inner ℝ (-t) (1 : ℝ)) * Complex.I) •
      (𝓕 tripleC) (-t)) = singularIntegrand := by
    funext t
    rw [singularIntegrand, fourier_tripleC, phase, smul_eq_mul, mul_comm]
    simp only [Real.inner_apply, mul_one]
  rw [he, tripleC_eq] at h
  rw [h, Complex.ofReal_re]
  exact sqrtPulseTriple_lower

end Goldbach.IsolatedLoggap

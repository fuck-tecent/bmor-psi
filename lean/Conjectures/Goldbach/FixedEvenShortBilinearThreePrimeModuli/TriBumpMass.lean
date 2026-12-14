import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriData

/- TriBumpMass -/
section

/-! Normalization and a convenient bound on individual Fourier coefficients. -/

open MeasureTheory
open scoped FourierTransform
namespace Tri

theorem Wh_zero : Wh 0 = ((∫ x, W x : ℝ) : ℂ) := by
  rw [Wh, Real.fourier_real_eq_integral_exp_smul, ← integral_complex_ofReal]
  simp [Wc]

theorem W_mass : 1 ≤ (∫ x, W x) ∧ (∫ x, W x) ≤ 2 := by
  have hi (a b : ℝ) : Integrable ((Set.Icc a b).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const (C := (1:ℝ))
      (measure_Icc_lt_top (μ := volume) (a := a) (b := b)).ne).integrable_indicator measurableSet_Icc
  have hv (a b : ℝ) (hab : a ≤ b) :
      ∫ x, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) x = b - a := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  constructor
  · convert integral_mono (hi 1 2) W_integrable (fun x => ?_) using 1
    · rw [hv _ _ (by norm_num)]
      norm_num
    · by_cases hx : x ∈ Set.Icc (1:ℝ) 2
      · rw [Set.indicator_of_mem hx, W_one hx]
      · rw [Set.indicator_of_notMem hx]
        exact W_nonneg _
  · convert integral_mono W_integrable (hi (1/2) (5/2)) (fun x => ?_) using 1
    · rw [hv _ _ (by norm_num)]
      norm_num
    · by_cases hx : x ∈ Set.Icc (1/2:ℝ) (5/2)
      · rw [Set.indicator_of_mem hx]
        exact W_le_one _
      · rw [Set.indicator_of_notMem hx]
        exact le_of_eq (Function.notMem_support.mp (fun h => hx (W_support' h)))

theorem Wh_norm_le (x : ℝ) : ‖Wh x‖ ≤ 2 := by
  rw [Wh, Real.fourier_real_eq_integral_exp_smul]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ W_mass.2)
  apply le_of_eq
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [norm_smul, Wc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg _)]
  simp [Complex.norm_exp]

end Tri

end

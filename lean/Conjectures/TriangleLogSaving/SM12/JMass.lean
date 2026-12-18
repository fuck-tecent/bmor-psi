import Conjectures.TriangleLogSaving.SM12.JKernel

open Filter Metric MeasureTheory Set
open scoped Topology ENNReal

noncomputable section
namespace Mesh12.Jensen

def mass (r : ℝ) := ∫ z : ℂ, kern r z

theorem mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → c*r^2 ≤ mass r := by
  refine ⟨Real.pi * Real.log 2 / 4, by positivity, ?_⟩
  intro r hr hr₁
  let B : Set ℂ := ball 0 (r/2)
  have hB : MeasurableSet B := measurableSet_ball
  have hBfin : volume B ≠ ∞ := (isBounded_ball : Bornology.IsBounded B).measure_lt_top.ne
  have hk := kern_integrable hr₁
  have hi : Integrable (B.indicator (fun _ => Real.log 2)) :=
    (integrableOn_const hBfin).integrable_indicator hB
  have hle : B.indicator (fun _ => Real.log 2) ≤ᵐ[volume] kern r := by
    filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
    by_cases hzB : z ∈ B
    · have hzn : ‖z‖ < r/2 := mem_ball_zero_iff.mp hzB
      have hp := norm_pos_iff.mpr hz
      rw [Set.indicator_of_mem hzB, kern, ite_eq_left (by linarith), ← div_eq_mul_inv]
      exact Real.log_le_log (by norm_num) ((le_div_iff₀ hp).mpr (by linarith))
    · rw [Set.indicator_of_notMem hzB]
      exact kern_nonneg r z
  have hvol : volume.real B = (r/2)^2 * Real.pi := by
    rw [Measure.real, show B = ball (0:ℂ) (r/2) by rfl, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    simp
  calc
    _ = (∫ z : ℂ, B.indicator (fun _ => Real.log 2) z) := by
      rw [integral_indicator hB, setIntegral_const, hvol, smul_eq_mul]
      ring
    _ ≤ _ := integral_mono_ae hi hk hle

private theorem mass_pos {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) : 0 < mass r := by
  obtain ⟨c,hc,h⟩ := mass_lower
  exact (by positivity : 0 < c*r^2).trans_le (h r hr hr₁)

private theorem shift_integrable {r : ℝ} (hr₁ : r ≤ 1) (a : ℂ) :
    Integrable (fun z : ℂ => kern r (z-a)) :=
  (kern_integrable hr₁).comp_sub_right a

theorem approx_integrable (w : ℂ → ℂ) (hw : Continuous w) (a : ℂ) {r : ℝ}
    (_hr : 0 < r) (hr₁ : r ≤ 1) :
    Integrable (fun z => (kern r (z-a):ℂ)*w z) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn hw.continuousOn
  refine ((shift_integrable hr₁ a).mul_const C).mono' ?_ ?_
  · exact (shift_integrable hr₁ a).ofReal.aestronglyMeasurable.mul hw.aestronglyMeasurable
  · apply ae_of_all
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kern_nonneg r (z-a))]
    by_cases hz : ‖z-a‖ ≤ r
    · exact mul_le_mul_of_nonneg_left (hC z (mem_closedBall_iff_norm.mpr hz)) (kern_nonneg r _)
    · simp [kern,hz]

theorem approx (w : ℂ → ℂ) (hw : Continuous w) (a : ℂ) :
    Tendsto (fun r : ℝ => (∫ z : ℂ, (kern r (z-a):ℂ) * w z) / (mass r:ℂ))
      (𝓝[>] 0) (𝓝 (w a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := a)) (ε/2) (by positivity)
  have hb : Ioo (0:ℝ) (min δ 1) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (lt_min hδ zero_lt_one)
  filter_upwards [hb] with r hr
  have h₀ : 0 < r := hr.1
  have h₁ : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
  have hm := mass_pos h₀ h₁
  have hmC : (mass r:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hki := shift_integrable h₁ a
  have hwi := approx_integrable w hw a h₀ h₁
  have hri := hki.ofReal.mul_const (w a)
  have hei := approx_integrable (fun z => w z - w a) (hw.sub continuous_const) a h₀ h₁
  have hshift : (∫ z : ℂ, kern r (z-a)) = mass r := integral_sub_right_eq_self (kern r) a
  have hc : (∫ z : ℂ, (kern r (z-a):ℂ)*w a) = (mass r:ℂ)*w a := by
    rw [integral_mul_const, integral_complex_ofReal, hshift]
  have he :
      (∫ z : ℂ, (kern r (z-a):ℂ)*w z) - (mass r:ℂ)*w a =
        ∫ z : ℂ, (kern r (z-a):ℂ)*(w z-w a) := by
    rw [← hc]
    calc
      _ = ∫ z : ℂ, ((kern r (z-a):ℂ)*w z - (kern r (z-a):ℂ)*w a) := (integral_sub hwi hri).symm
      _ = _ := integral_congr_ae (ae_of_all _ fun z => (mul_sub _ _ _).symm)
  have hn : ‖∫ z : ℂ, (kern r (z-a):ℂ)*(w z-w a)‖ ≤ (ε/2)*mass r := by
    calc
      _ ≤ ∫ z : ℂ, ‖(kern r (z-a):ℂ)*(w z-w a)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℂ, (ε/2)*kern r (z-a) := by
        apply integral_mono hei.norm (hki.const_mul _)
        intro z
        simp only []
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kern_nonneg r _),
          mul_comm (ε/2)]
        by_cases hz : ‖z-a‖ ≤ r
        · apply mul_le_mul_of_nonneg_left _ (kern_nonneg r _)
          have hz' : dist z a < δ := by
            rw [dist_eq_norm]
            exact hz.trans_lt (hr.2.trans_le (min_le_left _ _))
          exact (by simpa only [dist_eq_norm] using H hz' : ‖w z-w a‖ < ε/2).le
        · simp [kern,hz]
      _ = _ := by rw [integral_const_mul,hshift]
  rw [dist_eq_norm]
  have he' : (∫ z : ℂ, (kern r (z-a):ℂ)*w z) / (mass r:ℂ) - w a =
      (∫ z : ℂ, (kern r (z-a):ℂ)*(w z-w a)) / (mass r:ℂ) := by
    rw [← he]
    field_simp
  rw [he', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  exact ((div_le_iff₀ hm).2 hn).trans_lt (by linarith)

end Mesh12.Jensen

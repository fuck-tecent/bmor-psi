import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.InductionError
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinSelector
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityCircle GouSmoothedBounds GouMellinSelector GouLaplaceDecay
namespace GouAveraging
noncomputable section

def phase (p:ℝ×ℝ) : ℂ := Complex.exp (-(freq p:ℂ)*I)
def average (f:(ℝ×ℝ)→ℂ) : ℂ := Complex.exp 20/4*∫p,phase p*f p ∂box

theorem phase_norm (p:ℝ×ℝ) : ‖phase p‖=1 := by
  simp [phase,Complex.norm_exp]

theorem continuous_smoothed (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q) {N:ℝ} (hN:32 ≤ N) :
    Continuous (fun v:ℝ=>smoothedTwist χ (scaled N v)) := by
  have hx:1 ≤ N/20:=by linarith
  have hs:=mangoldtWeight_summable hx
  unfold smoothedTwist
  apply continuous_tsum (u:=fun n=>‖mangoldtWeight (N/20) n‖)
  · intro n
    unfold scaled rate
    fun_prop
  · exact hs
  · intro n v
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,Complex.norm_exp,damped_norm]
    have he:(-(scaled N v*(n:ℂ))).re=-(n:ℝ)/(N/20):=by
      simp only [Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,scaled_re (by linarith : 0<N)]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)) (Real.exp_pos _).le

theorem continuous_box_integrable {f:(ℝ×ℝ)→ℂ} (hf:Continuous f) : Integrable f box := by
  have hi:IntegrableOn f (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) (volume.prod volume):=hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi
  apply hi.mono_measure
  unfold box
  exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

theorem average_sub {f g:(ℝ×ℝ)→ℂ} (hf:Continuous f) (hg:Continuous g) :
    average f-average g=average (fun p=>f p-g p) := by
  have hp:Continuous phase:=by unfold phase freq; fun_prop
  have hfi:Integrable (fun p=>phase p*f p) box:=continuous_box_integrable (hp.mul hf)
  have hgi:Integrable (fun p=>phase p*g p) box:=continuous_box_integrable (hp.mul hg)
  rw [average,average,average,← mul_sub,← integral_sub hfi hgi]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by ring

theorem average_bound {f:(ℝ×ℝ)→ℂ} {C:ℝ} (hc:∀ᵐp∂box,‖f p‖ ≤ C) :
    ‖average f‖ ≤ Real.exp 20*C := by
  have hi:=norm_integral_le_of_norm_le_const (μ:=box) (C:=C) (f:=fun p=>phase p*f p) (by
    filter_upwards [hc] with p hp
    simpa [norm_mul,phase_norm] using hp)
  rw [box_mass] at hi
  unfold average
  rw [norm_mul,norm_div,Complex.norm_exp]
  norm_num only [Complex.natCast_re,Complex.norm_ofNat]
  calc
    _ ≤ (Real.exp 20/4)*(C*4) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end
end GouAveraging

import Conjectures.Tfc.Tf044.PolarAngle
import Conjectures.Tfc.Tf044.PolarLog

noncomputable section
open MeasureTheory Set Metric Filter TfcTf000 TfcTf000.AlphaZero Real
open scoped ENNReal
namespace TF44
variable {N : ℕ}

private theorem polarInner (hn : 1 ≤ N) {v : ℝ → ℝ} (hv : Measurable v)
    {x : Space N} {t : ℝ} (hx : ‖x‖ = exp t) :
    ENNReal.ofReal (exp ((N:ℝ)*t)) * (∫⁻ y, polarIntegrand N v (x,y)) =
    ENNReal.ofReal (sphereCoefficient N) * (∫⁻ u : ℝ, logIntegrand N v (t,u)) := by
  rw [logPolar hn _ (by unfold polarIntegrand; fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (sphereCoefficient N)) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne t] with u hu
  exact polarAngle hn v hx hu

theorem polar (hn : 1 ≤ N) {v : ℝ → ℝ} (hv : Measurable v) :
    (∫⁻ p : Space N × Space N, ENNReal.ofReal (‖p.1-p.2‖^(-(N:ℝ))*
      ‖p.1‖^(-((N:ℝ)/2))*‖p.2‖^(-((N:ℝ)/2))*(v (log ‖p.1‖)-v (log ‖p.2‖))^2)
      ∂volume.prod volume) =
    ENNReal.ofReal (sphereCoefficient N ^ 2)*(∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      (exp (-((N:ℝ)/2)*|p.1-p.2|)/(1-exp (-2*|p.1-p.2|))*(v p.1-v p.2)^2)
      ∂volume.prod volume) := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have hs : (volume : Measure (Space N)).toSphere univ = ENNReal.ofReal (sphereCoefficient N) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),← Measure.real,
      Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin,sphereCoefficient_eq_dimension_ballVolume hn]
    rfl
  have hi : Measurable (polarIntegrand N v) := by unfold polarIntegrand; fun_prop
  have hj : Measurable (logIntegrand N v) := by unfold logIntegrand; fun_prop
  change (∫⁻ p, polarIntegrand N v p ∂volume.prod volume) =
    ENNReal.ofReal (sphereCoefficient N ^ 2)*(∫⁻ p, logIntegrand N v p ∂volume.prod volume)
  rw [lintegral_prod _ hi.aemeasurable,lintegral_prod _ hj.aemeasurable,logPolar hn _ hi.lintegral_prod_right',
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have eq (θ : sphere (0:Space N) 1) : ‖exp t • θ.val‖ = exp t := by
    rw [norm_smul,Real.norm_of_nonneg (exp_pos t).le,mem_sphere_zero_iff_norm.mp θ.2,mul_one]
  simp_rw [fun θ => polarInner hn hv (eq θ)]
  rw [lintegral_const,hs,sq,ENNReal.ofReal_mul (sphereCoefficient_pos hn).le]
  ac_rfl
end TF44

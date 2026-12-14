import Conjectures.Tfc.Tf044.Poisson

noncomputable section
open MeasureTheory Set Metric Filter TfcTf000 TfcTf000.AlphaZero Real
open scoped ENNReal
namespace TF44
variable {N : ℕ}

theorem polarIdentity (n σ t u d : ℝ) :
    exp (n*t) * (exp (n*u) *
      ((exp t^(-(n/2)) * exp u^(-(n/2)) * d^2) *
        (σ * (max (exp t) (exp u))^(-n)/(1-(min (exp t) (exp u)/max (exp t) (exp u))^2)))) =
    σ*(exp (-(n/2)*|t-u|)/(1-exp (-2*|t-u|))*d^2) := by
  have he : (min (exp t) (exp u)/max (exp t) (exp u))^2 = exp (-2*|t-u|) := by
    rcases le_total t u with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left (exp_le_exp.mpr h),
        max_eq_right (exp_le_exp.mpr h),← exp_sub, sq,← exp_add]
      congr 1
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right (exp_le_exp.mpr h),
      max_eq_left (exp_le_exp.mpr h),← exp_sub,sq,← exp_add]
    congr 1
    ring
  have hh : exp (n*t)*exp (n*u)*exp t^(-(n/2))*exp u^(-(n/2))*
      (max (exp t) (exp u))^(-n) = exp (-(n/2)*|t-u|) := by
    rcases le_total t u with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (exp_le_exp.mpr h),
        ← exp_mul,← exp_mul,← exp_mul,← exp_add,← exp_add,← exp_add,← exp_add]
      congr 1
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (exp_le_exp.mpr h),
      ← exp_mul,← exp_mul,← exp_mul,← exp_add,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  rw [he,← hh]
  ring

def polarIntegrand (N : ℕ) (v : ℝ → ℝ) (p : Space N × Space N) :=
  ENNReal.ofReal (‖p.1-p.2‖^(-(N:ℝ))*‖p.1‖^(-((N:ℝ)/2))*‖p.2‖^(-((N:ℝ)/2))*
    (v (log ‖p.1‖)-v (log ‖p.2‖))^2)
def logIntegrand (N : ℕ) (v : ℝ → ℝ) (p : ℝ × ℝ) :=
  ENNReal.ofReal (exp (-((N:ℝ)/2)*|p.1-p.2|)/(1-exp (-2*|p.1-p.2|))*(v p.1-v p.2)^2)

theorem polarAngle (hn : 1 ≤ N) (v : ℝ → ℝ) {x : Space N} {t u : ℝ}
    (hx : ‖x‖ = exp t) (htu : u ≠ t) :
    ENNReal.ofReal (exp ((N:ℝ)*t)) * (ENNReal.ofReal (exp ((N:ℝ)*u)) *
      ∫⁻ θ : sphere (0:Space N) 1, polarIntegrand N v (x,exp u • θ.val) ∂volume.toSphere) =
      ENNReal.ofReal (sphereCoefficient N) * logIntegrand N v (t,u) := by
  let B := exp t^(-((N:ℝ)/2)) * exp u^(-((N:ℝ)/2)) * (v t-v u)^2
  have bp : 0 ≤ B := by unfold B; positivity
  have eq (θ : sphere (0:Space N) 1) :
      polarIntegrand N v (x,exp u • θ.val) =
      ENNReal.ofReal B * ENNReal.ofReal (‖x-exp u • θ.val‖^(-(N:ℝ))) := by
    unfold polarIntegrand
    simp only [hx,norm_smul,Real.norm_of_nonneg (exp_pos u).le,
      mem_sphere_zero_iff_norm.mp θ.2,mul_one,log_exp]
    rw [← ENNReal.ofReal_mul bp]
    unfold B
    congr 1
    ring
  have hp := poisson hn (hx.symm ▸ exp_pos t : 0 < ‖x‖) (exp_pos u)
    (by rw [hx]; exact fun h => htu (exp_injective h.symm))
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hp,hx,
    ← ENNReal.ofReal_mul bp,← ENNReal.ofReal_mul (exp_pos _).le]
  unfold logIntegrand
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (sphereCoefficient_pos hn).le]
  exact congrArg ENNReal.ofReal (polarIdentity _ _ _ _ _)
end TF44

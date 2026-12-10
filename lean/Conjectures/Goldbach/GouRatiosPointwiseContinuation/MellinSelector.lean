import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Laplace
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.LaplaceDecay
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Selector
open scoped Topology
open MeasureTheory Set Filter Complex
namespace GouMellinSelector
noncomputable section

def box : Measure (ℝ×ℝ) := (volume.restrict (Ioc (-1) 1)).prod (volume.restrict (Ioc (-1) 1))
instance : IsFiniteMeasure box := by unfold box; infer_instance

def freq (p:ℝ×ℝ) : ℝ := Real.pi*(p.1+p.2)

theorem freq_measurable : Measurable freq := by unfold freq; fun_prop

theorem oscillation_integrable (x:ℝ) : Integrable (fun p=>GouLaplace.oscillation (freq p) x) box := by
  apply (integrable_const (1:ℝ)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold GouLaplace.oscillation freq
    fun_prop
  · exact Eventually.of_forall fun p=>by rw [GouLaplace.oscillation_norm]

theorem selector_box (x:ℝ) :
    (GouExactSelector.select x:ℂ) = Complex.exp 20/4*Complex.exp (-20*(x:ℂ))*
      (∫ p, GouLaplace.oscillation (freq p) x ∂box) := by
  rw [GouExactSelector.selector_double_integral]
  have he (t u:ℝ) : Complex.exp (((Real.pi*(x-1)*(t+u):ℝ):ℂ)*Complex.I) =
      GouLaplace.oscillation (freq (t,u)) x := by
    unfold GouLaplace.oscillation freq
    congr 1
    push_cast
    ring
  simp_rw [he, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  rw [← integral_prod _ (oscillation_integrable x)]
  have he' : Complex.exp (20*(1-(x:ℂ))) = Complex.exp 20*Complex.exp (-20*(x:ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he']
  unfold box
  ring

theorem mellin_selector {s:ℂ} (hs:0<s.re) :
    mellin (fun x:ℝ=>(GouExactSelector.select x:ℂ)) s = Complex.exp 20/4 *
      ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*(GouLaplaceDecay.rate (freq p))^(-s)*Complex.Gamma s ∂box := by
  have hf := GouLaplace.oscillatory_fubini box freq_measurable hs
  unfold mellin
  simp only [smul_eq_mul]
  have he (x:ℝ) : (x:ℂ)^(s-1)*(GouExactSelector.select x:ℂ) =
      (Complex.exp 20/4)*(GouLaplace.kernel s 20 x *
        (∫ p, GouLaplace.oscillation (freq p) x ∂box)) := by
    rw [selector_box]
    unfold GouLaplace.kernel
    ring
  simp_rw [he]
  rw [MeasureTheory.integral_const_mul, hf]
  rfl

theorem freq_bound_ae : ∀ᵐ p ∂box, |freq p|≤2*Real.pi := by
  have hp : ∀ᵐ p ∂box, p∈Ioc (-1:ℝ) 1 ×ˢ Ioc (-1:ℝ) 1 := by
    unfold box
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [hp] with p hp
  unfold freq
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have hab : |p.1+p.2|≤2 := abs_le.mpr ⟨by linarith [hp.1.1,hp.2.1],by linarith [hp.1.2,hp.2.2]⟩
  nlinarith [Real.pi_pos]

theorem box_mass : box.real Set.univ=4 := by
  unfold box
  simp [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
  norm_num

theorem mellin_decay (a b:ℝ) (ha:0<a) :
    ∃ C:ℝ, 0<C ∧ ∀ σ y:ℝ, σ∈Icc a b → 1≤|y| →
      ‖mellin (fun x:ℝ=>(GouExactSelector.select x:ℂ)) ((σ:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        C*|y|^(σ-1/2)*Real.exp (-(Real.pi/3)*|y|) := by
  obtain ⟨C,hC,hbd⟩ := GouLaplaceDecay.gamma_rate_bound a b ha.le
  refine ⟨Real.exp 20*C, mul_pos (Real.exp_pos _) hC, ?_⟩
  intro σ y hσ hy
  rw [mellin_selector (by simpa using ha.trans_le hσ.1), norm_mul, norm_div,
    Complex.norm_exp]
  simp only [show (20:ℂ).re=20 from by norm_num, show ‖(4:ℂ)‖=(4:ℝ) from by norm_num]
  have hint := MeasureTheory.norm_integral_le_of_norm_le_const (μ:=box)
    (C:=C*|y|^(σ-1/2)*Real.exp (-(Real.pi/3)*|y|)) (f:=fun p=>
      Complex.exp (-(freq p:ℂ)*Complex.I)*(GouLaplaceDecay.rate (freq p))^(-((σ:ℂ)+(y:ℂ)*Complex.I))*
      Complex.Gamma ((σ:ℂ)+(y:ℂ)*Complex.I)) ?_
  · rw [box_mass] at hint
    have hh := mul_le_mul_of_nonneg_left hint (show 0≤Real.exp 20/4 by positivity)
    nlinarith
  · filter_upwards [freq_bound_ae] with p hp
    have he : ‖Complex.exp (-(freq p:ℂ)*Complex.I)‖=1 := by rw [Complex.norm_exp]; simp
    rw [mul_assoc, norm_mul, he, one_mul]
    exact hbd σ y (freq p) hσ hy hp

end
end GouMellinSelector

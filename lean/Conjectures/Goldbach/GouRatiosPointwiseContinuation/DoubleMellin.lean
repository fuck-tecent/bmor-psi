import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinSelector
open scoped Topology
open MeasureTheory Set Filter Complex
open GouMellinSelector GouLaplace GouLaplaceDecay
namespace GouDoubleMellin
noncomputable section

def wave (v x:ℝ) : ℂ := Complex.exp ((v:ℂ)*Complex.I*(x:ℂ))
def amplitude (s:ℂ) (p:ℝ×ℝ) : ℂ := (rate (freq p))^(-s)*Complex.Gamma s

theorem wave_norm (v x:ℝ) : ‖wave v x‖=1 := by
  rw [wave, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem wave_integrable (x:ℝ) : Integrable (fun p=>wave (freq p) x) box := by
  apply (integrable_const (1:ℝ)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold wave freq
    fun_prop
  · exact Eventually.of_forall fun p=>by rw [wave_norm]

theorem amplitude_integrable {s:ℂ} (hs:0 ≤ s.re) : Integrable (amplitude s) box := by
  apply (integrable_const (Real.exp (Real.pi/6*|s.im|)*‖Complex.Gamma s‖)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    rw [continuous_iff_continuousAt]
    intro p
    unfold amplitude
    apply ContinuousAt.mul _ continuousAt_const
    have hr : ContinuousAt (fun p:ℝ×ℝ=>rate (freq p)) p := by
      unfold rate freq
      fun_prop
    exact hr.cpow continuousAt_const (Or.inl (by rw [rate_re]; norm_num))
  · filter_upwards [freq_bound_ae] with p hp
    rw [amplitude, norm_mul]
    exact mul_le_mul_of_nonneg_right (rate_power_bound hp s hs) (norm_nonneg _)

theorem oscillation_add (v x y:ℝ) : oscillation v (x+y)=wave v x*oscillation v y := by
  unfold wave GouLaplace.oscillation
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_phase (v x:ℝ) : wave v x*Complex.exp (-(v:ℂ)*Complex.I)=oscillation v x := by
  unfold wave GouLaplace.oscillation
  rw [← Complex.exp_add]
  congr 1
  ring

theorem inner_transform {t:ℂ} (ht:0<t.re) (x:ℝ) :
    (∫ y:ℝ in Ioi 0, kernel t 20 y*(∫ p, oscillation (freq p) (x+y) ∂box)) =
      ∫ p, amplitude t p*oscillation (freq p) x ∂box := by
  simp_rw [oscillation_add]
  rw [oscillatory_fubini_weighted box freq_measurable (wave_integrable x) ht]
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by
    unfold amplitude rate
    calc
      _ = (wave (freq p) x*Complex.exp (-(freq p:ℂ)*Complex.I))*
        ((20-(freq p:ℂ)*Complex.I)^(-t)*Complex.Gamma t) := by ring
      _ = _ := by rw [wave_phase]; ring

def doubleKernel (s t:ℂ) : ℂ := ∫ x:ℝ in Ioi 0, kernel s 20 x*
  (∫ y:ℝ in Ioi 0, kernel t 20 y*(∫ p, oscillation (freq p) (x+y) ∂box))

theorem doubleKernel_eq {s t:ℂ} (hs:0<s.re) (ht:0<t.re) :
    doubleKernel s t = Complex.Gamma s*Complex.Gamma t*
      ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*(rate (freq p))^(-(s+t)) ∂box := by
  unfold doubleKernel
  simp_rw [inner_transform ht]
  rw [oscillatory_fubini_weighted box freq_measurable (amplitude_integrable ht.le) hs,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by
    have hn : rate (freq p)≠0 := by intro h; have hh:=rate_re (freq p); rw [h] at hh; norm_num at hh
    have hp : (rate (freq p))^(-t)*(rate (freq p))^(-s)=(rate (freq p))^(-(s+t)) := by
      rw [← Complex.cpow_add _ _ hn]
      congr 1
      ring
    change amplitude t p*(Complex.exp (-(freq p:ℂ)*Complex.I)*(rate (freq p))^(-s)*Complex.Gamma s)=_
    unfold amplitude
    calc
      _ = Complex.Gamma s*Complex.Gamma t*(Complex.exp (-(freq p:ℂ)*Complex.I)*
        ((rate (freq p))^(-t)*(rate (freq p))^(-s))) := by ring
      _ = _ := by rw [hp]

def doubleMellin (s t:ℂ) : ℂ := ∫ x:ℝ in Ioi 0, ∫ y:ℝ in Ioi 0,
  (x:ℂ)^(s-1)*(y:ℂ)^(t-1)*(GouExactSelector.select (x+y):ℂ)

theorem doubleMellin_eq_kernel (s t:ℂ) :
    doubleMellin s t = Complex.exp 20/4*doubleKernel s t := by
  have he (x y:ℝ) : (x:ℂ)^(s-1)*(y:ℂ)^(t-1)*(GouExactSelector.select (x+y):ℂ) =
      (Complex.exp 20/4)*(kernel s 20 x*(kernel t 20 y*
        (∫ p, GouLaplace.oscillation (freq p) (x+y) ∂box))) := by
    rw [selector_box]
    have hexp : Complex.exp (-20*((x+y:ℝ):ℂ))=Complex.exp (-20*(x:ℂ))*Complex.exp (-20*(y:ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    unfold kernel
    ring
  unfold doubleMellin doubleKernel
  simp_rw [he, integral_const_mul]

theorem doubleMellin_formula {s t:ℂ} (hs:0<s.re) (ht:0<t.re) :
    doubleMellin s t = Complex.Gamma s*Complex.Gamma t/Complex.Gamma (s+t)*
      mellin (fun x:ℝ=>(GouExactSelector.select x:ℂ)) (s+t) := by
  have hst : 0<(s+t).re := by rw [Complex.add_re]; linarith
  have hg : Complex.Gamma (s+t)≠0 := Complex.Gamma_ne_zero_of_re_pos hst
  rw [doubleMellin_eq_kernel, doubleKernel_eq hs ht, mellin_selector hst, integral_mul_const]
  let J : ℂ := ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*(rate (freq p))^(-(s+t)) ∂box
  change Complex.exp 20/4*(Complex.Gamma s*Complex.Gamma t*J)=
    Complex.Gamma s*Complex.Gamma t/Complex.Gamma (s+t)*(Complex.exp 20/4*(J*Complex.Gamma (s+t)))
  field_simp

end
end GouDoubleMellin

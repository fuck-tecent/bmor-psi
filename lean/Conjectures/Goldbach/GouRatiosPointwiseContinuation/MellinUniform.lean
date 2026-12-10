import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GammaUniform
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.DoubleMellin
open scoped Topology
open Complex Set MeasureTheory
open GouLaplaceDecay GouMellinSelector GouDoubleMellin
namespace GouMellinUniform
noncomputable section

def mixing (z:ℂ) : ℂ := Complex.exp 20/4*
  ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*(rate (freq p))^(-z) ∂box

theorem doubleMellin_eq_mixing {s t:ℂ} (hs:0<s.re) (ht:0<t.re) :
    doubleMellin s t=Complex.Gamma s*Complex.Gamma t*mixing (s+t) := by
  rw [doubleMellin_eq_kernel,doubleKernel_eq hs ht]
  unfold mixing
  ring

theorem mixing_bound {z:ℂ} (hz:0 ≤ z.re) : ‖mixing z‖≤Real.exp 20*Real.exp (Real.pi/6*|z.im|) := by
  have hint := norm_integral_le_of_norm_le_const (μ:=box)
    (C:=Real.exp (Real.pi/6*|z.im|)) (f:=fun p=>Complex.exp (-(freq p:ℂ)*Complex.I)*(rate (freq p))^(-z)) ?_
  · rw [box_mass] at hint
    unfold mixing
    rw [norm_mul,norm_div,Complex.norm_exp]
    simp only [show (20:ℂ).re=20 by norm_num,show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
    have hh:=mul_le_mul_of_nonneg_left hint (show 0≤Real.exp 20/4 by positivity)
    nlinarith
  · filter_upwards [freq_bound_ae] with p hp
    rw [norm_mul,Complex.norm_exp]
    have he : (-(freq p:ℂ)*Complex.I).re=0 := by simp
    rw [he,Real.exp_zero,one_mul]
    exact rate_power_bound hp z hz

theorem doubleMellin_decay : ∃ K:ℝ, 0<K ∧ ∀ s t:ℂ,
    1/8 ≤ s.re → s.re≤7/8 → 1/8≤t.re → t.re≤7/8 →
    ‖doubleMellin s t‖≤K*(1+|s.im|)*(1+|t.im|)*
      Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)) := by
  obtain ⟨K,hK,hG⟩ := GouGammaUniform.gamma_norm_bound
  refine ⟨K^2*Real.exp 20,by positivity,?_⟩
  intro s t hs0 hs1 ht0 ht1
  rw [doubleMellin_eq_mixing (by linarith) (by linarith),norm_mul,norm_mul]
  have hJ:=mixing_bound (z:=s+t) (by rw [Complex.add_re]; linarith)
  have hGs:=hG s hs0 hs1
  have hGt:=hG t ht0 ht1
  have hexp : Real.exp (-(Real.pi/2)*|s.im|)*Real.exp (-(Real.pi/2)*|t.im|)*
      Real.exp (Real.pi/6*|(s+t).im|)≤Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)) := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Complex.add_im]
    nlinarith [abs_add_le s.im t.im,Real.pi_pos]
  calc
    _ ≤ (K*(1+|s.im|)*Real.exp (-(Real.pi/2)*|s.im|))*
      (K*(1+|t.im|)*Real.exp (-(Real.pi/2)*|t.im|))*
      (Real.exp 20*Real.exp (Real.pi/6*|(s+t).im|)) := by gcongr
    _ = (K^2*Real.exp 20)*(1+|s.im|)*(1+|t.im|)*
      (Real.exp (-(Real.pi/2)*|s.im|)*Real.exp (-(Real.pi/2)*|t.im|)*Real.exp (Real.pi/6*|(s+t).im|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end
end GouMellinUniform

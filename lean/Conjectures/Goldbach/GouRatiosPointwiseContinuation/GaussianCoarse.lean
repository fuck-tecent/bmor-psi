import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Boundary
open scoped Topology Classical
open Complex Set Filter
open GouMainAnalytic GouKernelBounds GouAffineContinuation GouRatiosInput
namespace GouGaussianCoarse
noncomputable section

theorem coarse_log_bound (hGRH:GouRatioBounds.GRH) {η ε:ℝ} (hη:0<η) (hη4:η≤1/4) (hε:0<ε) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ A B c d:ℝ,
      |c|≤1 → |d|≤1 → 1≤|c+d| → ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      |A|≤10*Real.log (2*(q:ℝ)) → |B|≤10*Real.log (2*(q:ℝ)) →
      |s.im|≤10*Real.log (2*(q:ℝ)) → |t.im|≤10*Real.log (2*(q:ℝ)) →
      ∀ z:ℂ, z∈strip → ‖errorPath q A B c d s t z‖≤
        K*(q:ℝ)^(10+ε)*(1+|z.im|)^10 := by
  obtain ⟨K,hK,hE⟩ := GouErrorCrude.error_bound hGRH η hη hη4
  obtain ⟨C,hC,hL⟩ := GouGaussianBounds.logarithmic_power_bound 10 ε (by norm_num) hε
  refine ⟨K*80^10*C,by positivity,?_⟩
  intro q _ hq A B c d hc hd hcd s t hs ht hA hB hS hT z hz
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := by linarith
  have hlog : 0≤Real.log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
  have hh : height (GouAffineContinuation.arg A c z) (GouAffineContinuation.arg B d z) s t≤
      80*(1+Real.log (2*(q:ℝ)))*(1+|z.im|) := by
    apply (GouErrorCrude.affine_height_bound A B c d hc hd s t z).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hl := hL (q:ℝ) hq1
  rw [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] at hl
  apply (hE q hq A B c d hc hd hcd s t hs ht z hz).trans
  calc
    _ ≤ K*(q:ℝ)^10*(80*(1+Real.log (2*(q:ℝ)))*(1+|z.im|))^10 := by
      gcongr
      exact (GouMainBound.height_pos _ _ _ _).trans' (by norm_num)
    _ = K*80^10*(q:ℝ)^10*(1+Real.log (2*(q:ℝ)))^10*(1+|z.im|)^10 := by ring
    _ ≤ K*80^10*(q:ℝ)^10*(C*(q:ℝ)^ε)*(1+|z.im|)^10 := by gcongr
    _ = _ := by
      rw [Real.rpow_add hq0,show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast]
      ring

theorem damp_right {F:ℂ→ℂ} {K q ε:ℝ} (hK:0<K) (hq:0<q)
    (hF:∀ z:ℂ, z.re=1/8 → ‖F z‖≤K*q^(10+ε)*(1+|z.im|)^10) :
    ∀ z:ℂ, z.re=1/8 → ‖GouInterpolation.damp F z‖≤K*Real.exp (1/64)*Real.exp 25*q^(10+ε) := by
  intro z hz
  rw [GouInterpolation.damp,norm_mul,Complex.norm_exp]
  have hre : (z^2).re=1/64-z.im^2 := by simp [pow_two,Complex.mul_re,hz]; ring
  rw [hre]
  have hg:=GouInterpolation.polynomial_gaussian_bound 10 z.im (by norm_num)
  norm_num only [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] at hg
  calc
    _ ≤ Real.exp (1/64-z.im^2)*(K*q^(10+ε)*(1+|z.im|)^10) := mul_le_mul_of_nonneg_left (hF z hz) (Real.exp_pos _).le
    _ = K*q^(10+ε)*Real.exp (1/64)*((1+|z.im|)^10*Real.exp (-z.im^2)) := by rw [sub_eq_add_neg,Real.exp_add]; ring
    _ ≤ K*q^(10+ε)*Real.exp (1/64)*Real.exp 25 := by gcongr; rw [← Real.rpow_natCast (1+|z.im|) 10]; exact hg
    _ = _ := by ring

theorem damp_left_tail {F:ℂ→ℂ} {K q ε ω:ℝ} (hK:0<K) (hq:3≤q) (hω:ω≤1/2)
    (hF:∀ z:ℂ, z.re=0 → ‖F z‖≤K*q^(10+ε)*(1+|z.im|)^10) :
    ∀ z:ℂ, z.re=0 → 80*Real.log (2*q)≤|z.im| →
      ‖GouInterpolation.damp F z‖≤K*Real.exp 50*q^(-ω+ε) := by
  intro z hz hy
  have hq0 : 0<q := by linarith
  rw [GouInterpolation.damp,norm_mul,Complex.norm_exp]
  have hre : (z^2).re= -z.im^2 := by simp [pow_two,Complex.mul_re,hz]
  rw [hre]
  have hg:=GouGaussianBounds.polynomial_gaussian_half 10 z.im (by norm_num)
  norm_num only [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] at hg
  have ht:=GouGaussianBounds.tail_gaussian hq hy
  calc
    _ ≤ Real.exp (-z.im^2)*(K*q^(10+ε)*(1+|z.im|)^10) := mul_le_mul_of_nonneg_left (hF z hz) (Real.exp_pos _).le
    _ = K*q^(10+ε)*((1+|z.im|)^10*Real.exp (-z.im^2/2))*Real.exp (-z.im^2/2) := by
      have he : Real.exp (-z.im^2)=Real.exp (-z.im^2/2)*Real.exp (-z.im^2/2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ K*q^(10+ε)*Real.exp 50*q^(-11:ℝ) := by gcongr; rw [← Real.rpow_natCast (1+|z.im|) 10]; exact hg
    _ = K*Real.exp 50*q^(-1+ε) := by
      calc
        _ = K*Real.exp 50*(q^(10+ε)*q^(-11:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hq0]; congr 2 <;> ring
    _ ≤ _ := by gcongr <;> linarith

end
end GouGaussianCoarse

import Conjectures.Goldbach.Ogp05Divisor.AdPMert
import Conjectures.Goldbach.Ogp05Divisor.AdPVal

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

theorem p_mean (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X)) :
    (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      47 * (↑(4*X:ℕ):ℝ) * ((∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1 / N p) + 1) := by
  rw [sum_congr rfl (fun _ hz => p_rest_eq X hP hz),sum_add_distrib,mul_add,mul_one]
  apply add_le_add
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun p hp =>
      p_hit_sum _ (mem_gPrimaryPrimes.mp (mem_sdiff.mp hp).1).1.2.ne_zero
  rw [sum_comm]
  simp_rw [sum_comm (s:=p_ball (4*X))]
  exact p_power_sum _

theorem p_in (X : ℕ) (hx : 1 ≤ (X:ℝ)) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    As05.Z w ∈ p_ball (4*X) ∧ As05.Z w + 1 ∈ p_ball (4*X) := by
  obtain ⟨h,h₁,h₂⟩ := As05.in_S.mp hw
  rw [mem_disk] at h
  constructor
  · exact mem_erase.mpr ⟨h₁,mem_disk.mpr (by push_cast; linarith)⟩
  · refine mem_erase.mpr ⟨h₂,mem_disk.mpr ?_⟩
    push_cast
    have ht := N_add (As05.Z w) 1
    rw [N_one] at ht
    linarith

theorem p_pull (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (f : ℤ × ℤ → G) (hf : Function.Injective f)
    (hg : ∀ w ∈ As05.S X, f w ∈ p_ball (4*X)) :
    (∑ w ∈ As05.S X, p_rest X (f w)) ≤ ∑ z ∈ p_ball (4*X), p_rest X z := by
  rw [← sum_image (f:=p_rest X) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg)
    (fun _ hz _ => p_rest_nn X hP hz)

theorem p_phase (s t : ℝ) : ‖phase s - phase t‖ ≤ 2*|s-t| := by
  have he : phase s - phase t = (phase (s-t) - 1)*phase t := by
    unfold phase
    rw [sub_mul,← Complex.exp_add,one_mul,Complex.ofReal_sub]
    ring_nf
  rw [he,norm_mul,show ‖phase t‖ = 1 from Complex.norm_exp_I_mul_ofReal t,mul_one]
  by_cases h : |s-t| ≤ 1
  · have hh : ‖Complex.I * (↑(s-t):ℂ)‖ = |s-t| := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.norm_exp_sub_one_le (hh.trans_le h)).trans_eq (by rw [hh])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,phase,Complex.norm_exp_I_mul_ofReal]
  linarith

theorem p_loc (X : ℕ) (hx : 1 ≤ (X:ℝ)) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (t : ℝ) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    ‖phase (t * ((omega (As05.Z w + 1) : ℝ) - (omega (As05.Z w) : ℝ))) -
      phase (t * ((small X (As05.Z w + 1) : ℝ) - (small X (As05.Z w) : ℝ)))‖ ≤
      2*|t| *(p_rest X (As05.Z w + 1) + p_rest X (As05.Z w)) := by
  refine (p_phase _ _).trans ?_
  rw [← mul_sub,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sub_sub_sub_comm]
  exact le_trans (abs_sub _ _) (by
    change |p_rest X (As05.Z w+1)| + |p_rest X (As05.Z w)| ≤ _
    rw [abs_of_nonneg (p_rest_nn X hP (p_in X hx hw).2),
      abs_of_nonneg (p_rest_nn X hP (p_in X hx hw).1)])

theorem tail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    ‖total X t - trunc X t‖ ≤ C * |t| * log (V X) := by
  obtain ⟨C,hc,h⟩ := p_complement
  refine ⟨752*(C+1),by positivity,?_⟩
  filter_upwards [h,p_y_event,eventually_ge_atTop 10000] with X hx hv hg
  intro t
  have hX : 1 ≤ (X:ℝ) := by linarith [hv.1]
  have hS := As05.S_lower hg
  have hs : 0 < ((As05.S X).card:ℝ) := by linarith
  have hm : (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      188 * (As05.S X).card * ((C+1)*log (V X)) := by
    refine (p_mean X hx.1).trans ?_
    push_cast
    have hl := hv.2.1
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p)+1 ≤ (C+1)*log (V X)
        by linarith [hx.2]) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₁ := (p_pull X hx.1 As05.Z As05.Z_inj (fun _ hw => (p_in X hX hw).1)).trans hm
  have h₂ := (p_pull X hx.1 (fun w => As05.Z w + 1)
    (fun _ _ h => As05.Z_inj (add_right_cancel h)) (fun _ hw => (p_in X hX hw).2)).trans hm
  rw [total,trunc,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun _ hw => p_loc X hX hx.1 t hw)).trans ?_)
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity : 0 ≤ 2*|t|)).trans_eq ?_
  ring

end Dv05Aux

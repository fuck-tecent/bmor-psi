import Conjectures.TriangleLogSaving.Lc3.PLD

noncomputable section
namespace TwP
open Complex MeasureTheory Set Filter Goldbach GoldbachSmoothing
open scoped Topology

lemma kernel_tail (N : ℕ) (hN : 0<N) (B : ℝ) (hb : N+1 ≤ B) (s : ℂ) (hs : s.re ≤ 3/2)
    (hp : 0 < |s.im|) : ‖kernel N 1 s‖ ≤ 2*B^3 / s.im^2 := by
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h1 : ((N:ℝ)+1)^(s.re+1) ≤ B^3 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤(N:ℝ)+1)
      (show s.re+1 ≤ ((3:ℕ):ℝ) by norm_num; linarith)).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hb _
  have h2 : (N:ℝ)^(s.re+1) ≤ B^3 := by
    apply (Real.rpow_le_rpow_of_exponent_le hx
      (show s.re+1 ≤ ((3:ℕ):ℝ) by norm_num; linarith)).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : s.im ^2 ≤ 1*‖s‖*‖s+1‖ := by
    rw [← sq_abs,sq,one_mul]
    exact mul_le_mul (abs_im_le_norm _) (by simpa using abs_im_le_norm (s+1))
      (by positivity) (by positivity)
  refine (norm_kernel_le_tail (s:=s) (by positivity : 0 < (N:ℝ)) one_pos).trans ?_
  apply div_le_div₀ _ (by linarith only [h1,h2]) _ h3
  · have hB : 0 < B := by linarith
    positivity
  · rw [← sq_abs]
    positivity

lemma kernel_left (N : ℕ) (hN : 0<N) (B : ℝ) (hB : 4≤B) (hb : N+1 ≤ B)
    (s : ℂ) (hs : s.re = (Real.log B)⁻¹) :
    ‖kernel N 1 s‖ ≤ 2 * Real.exp 1 * Real.log B / (1+|s.im|) := by
  have hl := logB hB
  have hl0 : 0 < Real.log B := by linarith
  have hs0 : 0 < s.re := hs.symm ▸ (inv_pos.mpr hl0)
  have hs1 := Complex.re_le_norm s
  have hs2 := Complex.abs_im_le_norm s
  have hns : 0 < ‖s‖ := hs0.trans_le hs1
  have hlog : 1 ≤ Real.log B * ‖s‖ := by
    rw [hs] at hs1
    rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hl0).mp hs1
  have hd : 1 + |s.im| ≤ (2 * Real.log B) * ‖s‖ := by
    have hk := le_mul_of_one_le_left hns.le hl
    linarith only [hk,hs2,hlog]
  have hx : ((N:ℝ)+1)^s.re ≤ Real.exp 1 := by
    apply (Real.rpow_le_rpow (by positivity) hb hs0.le).trans
    rw [hs,Real.rpow_inv_log (by linarith) (by linarith)]
  refine (norm_kernel_le (by positivity : 0 < (N:ℝ)) one_pos hs0).trans ?_
  refine (div_le_div_of_nonneg_right hx hns.le).trans ?_
  rw [div_le_div_iff₀ hns (by positivity)]
  convert mul_le_mul_of_nonneg_left hd (Real.exp_pos 1).le using 1
  ring

end TwP
end

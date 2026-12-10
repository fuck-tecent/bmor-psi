import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior.Kernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior.Gamma
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior.Transform

open Complex
namespace ConcentratedExterior
noncomputable section

set_option maxRecDepth 6000 in
private lemma mellin_shift (z : ℂ) :
    mellin (fun x => (weight x:ℂ)) z = mellin (fun x => (ConcentratedTransform.select x:ℂ)) (z+64) := by
  rw [← mellin_cpow_smul (fun x => (ConcentratedTransform.select x:ℂ)) z (64:ℂ)]
  congr 1
  funext u
  have hs : sinc u = Real.sinc (Real.pi*(u-1)) := by
    unfold sinc
    by_cases h : u=1
    · simp [h]
    · rw [ite_eq_right h, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr h))]
  simp only [weight,ConcentratedTransform.select,hs,Complex.ofReal_mul,Complex.ofReal_pow,smul_eq_mul]
  rw [show (64:ℂ) = ((64:ℕ):ℂ) by norm_num, Complex.cpow_natCast]
  ring

private lemma gamma_shift (z : ℂ) (hz : 0 < z.re) (hu : z.re ≤ 4) (r : ℝ)
    (hi : |z.im| ≤ r) (n : ℕ) (hn : n ≤ 64) :
    ‖Gamma (z+n)‖ ≤ ‖Gamma z‖*(84+r)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < (z+(n:ℂ)).re := by simp; positivity
    have hne : z+(n:ℂ) ≠ 0 := by intro h;rw [h] at hpos;norm_num at hpos
    have hn' : (n:ℝ) ≤ 64 := by exact_mod_cast (show n ≤ 64 by omega)
    have hk : ‖z+(n:ℂ)‖ ≤ 84+r := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [abs_of_pos hpos];simp;linarith
    push_cast
    rw [← add_assoc, Complex.Gamma_add_one _ hne,norm_mul,pow_succ]
    calc
      _ ≤ (84+r)*(‖Gamma z‖*(84+r)^n) :=
        mul_le_mul hk (ih (by omega)) (norm_nonneg _) (by linarith [abs_nonneg z.im])
      _ = _ := by ring

private def P (x : ℝ) := (1+|x|)*(1+4*|x|)
private theorem strip (η x : ℝ) (he : 0<η) (he' : η ≤ 1/16) :
    ‖Gamma (point η x+1/2)‖ ≤ P x * Real.exp (-(Real.pi*|x|)/2) := by
  have h := ConcentratedGamma.gamma_strip (point η x+1/2) (by simp;linarith) (by simp;linarith)
  simp only [Complex.add_im,show ((1/2:ℂ)).im = 0 by norm_num,add_zero,point_im] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 1+|x|)
  · rw [Real.sqrt_le_left (by positivity)];nlinarith [abs_nonneg x]
  · rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg x, sq_nonneg |x|, mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg x)]

set_option maxRecDepth 6000 in
private theorem shift_decay (z : ℂ) (hz : 0 < z.re) (hu : z.re ≤ 4)
    (r : ℝ) (hi : |z.im| ≤ r) :
    ‖Gamma (z+64)/Gamma z * ConcentratedTransform.blend (z+64)‖ ≤
      (2:ℝ)^122 * Real.exp ((1+Real.arctan (Real.pi/42))*r) := by
  have h0 : 0 ≤ r := (abs_nonneg _).trans hi
  have hg : ‖Gamma (z+64) / Gamma z‖ ≤ (84+r)^64 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz)),mul_comm]
    simpa using gamma_shift z hz hu r hi 64 le_rfl
  have hb := ConcentratedTransform.mixing_bound (z+64) (by simp;linarith)
  have ha : 0 ≤ Real.arctan (Real.pi/42) := Real.arctan_nonneg.mpr (by positivity)
  have hscale : (84:ℝ)^(-(z+64).re) ≤ ((84:ℝ)^64)⁻¹ := by
    rw [← Real.rpow_natCast (84:ℝ) 64, ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num);simp;linarith
  have h84 : Real.exp 84 ≤ (2:ℝ)^122 := by
    rw [← Real.exp_log (show 0 < (2:ℝ)^122 by positivity),Real.log_pow]
    apply Real.exp_le_exp.mpr; push_cast; linarith only [Real.log_two_gt_d9]
  have hpoly : (84+r)^64 ≤ (84:ℝ)^64 * Real.exp r := by
    have ht : 84+r ≤ 84*Real.exp (r/64) := by linarith only [Real.add_one_le_exp (r/64),h0]
    calc
      _ ≤ (84*Real.exp (r/64))^64 := pow_le_pow_left₀ (by positivity) ht _
      _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; congr 2;push_cast;ring
  have he : Real.exp (Real.arctan (Real.pi/42)*|(z+64).im|) ≤
      Real.exp (Real.arctan (Real.pi/42)*r) := by
    apply Real.exp_le_exp.mpr;simpa using mul_le_mul_of_nonneg_left hi ha
  rw [norm_mul]
  calc
    _ ≤ ((84:ℝ)^64*Real.exp r)*(((2:ℝ)^122*((84:ℝ)^64)⁻¹)*Real.exp (Real.arctan (Real.pi/42)*r)) :=
      mul_le_mul (hg.trans hpoly) (hb.trans (mul_le_mul (mul_le_mul h84 hscale (by positivity) (by positivity)) he (by positivity) (by positivity))) (norm_nonneg _) (by positivity)
    _ = _ := by rw [show (1+Real.arctan (Real.pi/42))*r = r+Real.arctan (Real.pi/42)*r by ring,Real.exp_add];ring

theorem envelope (η x y : ℝ) (he : 0 < η) (he' : η ≤ 1/16) :
    ‖W (point η x) (point η y)‖ ≤ (2:ℝ)^122 *
      ((1+|x|)*(1+4*|x|))*((1+|y|)*(1+4*|y|)) *
      (Real.exp (-(9/20)*|x|)*Real.exp (-(9/20)*|y|)) := by
  let z := point η x + point η y + 1
  let r := |x|+|y|
  have hz : 0 < z.re := by simp [z];linarith
  have hu : z.re ≤ 4 := by simp [z];linarith
  have hi : |z.im| ≤ r := by simpa [z,r] using abs_add_le x y
  have h0 : 0 ≤ r := add_nonneg (abs_nonneg _) (abs_nonneg _)
  unfold W
  change ‖_ * _ / Gamma z * mellin _ z‖ ≤ _
  rw [mellin_shift,ConcentratedTransform.selector_split _ (by simp;linarith)]
  rw [show ∀ a b : ℂ, a*b/Gamma z*(Gamma (z+64)*ConcentratedTransform.blend (z+64)) =
    a*b*(Gamma (z+64)/Gamma z * ConcentratedTransform.blend (z+64)) by intros;ring]
  rw [norm_mul,norm_mul]
  have h := mul_le_mul (mul_le_mul (strip η x he he') (strip η y he he') (norm_nonneg _)
    (by positivity [show 0 ≤ P x by unfold P;positivity])) (shift_decay z hz hu r hi) (norm_nonneg _)
    (by positivity [show 0 ≤ P x by unfold P;positivity,show 0 ≤ P y by unfold P;positivity])
  apply h.trans
  have hθ : Real.arctan (Real.pi/42) ≤ Real.pi/42 := Real.arctan_le_self (by positivity)
  have hh : -(Real.pi/2)+(1+Real.arctan (Real.pi/42)) ≤ -(9/20:ℝ) := by linarith [Real.pi_gt_d2]
  have hd : Real.exp (-(Real.pi*|x|)/2)*Real.exp (-(Real.pi*|y|)/2)*
      Real.exp ((1+Real.arctan (Real.pi/42))*r) ≤
      Real.exp (-(9/20)*|x|)*Real.exp (-(9/20)*|y|) := by
    simp only [← Real.exp_add,Real.exp_le_exp]
    convert mul_le_mul_of_nonneg_right hh h0 using 1 <;> dsimp [r] <;> ring
  convert mul_le_mul_of_nonneg_left hd (show 0 ≤ (2:ℝ)^122*P x*P y by unfold P;positivity) using 1 <;> unfold P <;> ring
end
end ConcentratedExterior

import Conjectures.Goldbach.GmxRoughFifthMass.RampTransform

/-! Uniform bounds at the pole and on the critical line. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Ramp
open Real

lemma norm_atom (s : ℂ) (r L x : ℝ) :
    ‖atom s r L x‖ = exp ((s.re+r)*x-r*L) := by
  rw [atom,Complex.norm_exp]
  simp

lemma norm_denom (s : ℂ) (r : ℝ) : ‖(s+(r:ℂ))^2‖ = (s.re+r)^2 + s.im^2 := by
  rw [norm_pow,Complex.sq_norm,Complex.normSq_apply]
  simp [sq]

lemma exp_small : exp (7/20) ≤ 3/2 := by
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 7/40) (by norm_num)
  rw [show (7:ℝ)/20 = (7/40)+(7/40) by norm_num,exp_add,← sq]
  exact (pow_le_pow_left₀ (exp_pos _).le he 2).trans (by norm_num)

lemma exp_minus_six : exp (-6) ≤ 1/200 := by
  rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
  rw [show (6:ℝ) = (6:ℕ)* (1:ℝ) by norm_num,exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6)

lemma exp_neg_fifth {L : ℝ} (hl : 13 ≤ L) : exp (-(L/5)) ≤ 1/12 := by
  rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (exp_pos _).le
  rw [← exp_nat_mul, show (5:ℕ)*(L/5) = L by push_cast; ring]
  refine le_trans ?_ (exp_le_exp.mpr hl)
  rw [show (13:ℝ) = (13:ℕ)* (1:ℝ) by norm_num,exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 13)

lemma big_atom {s : ℂ} {L x : ℝ} (hl : 13 ≤ L) (hs : s.re ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    ‖atom s (61/5) L x‖ ≤ 1/200 * exp (-(L/5)) := by
  rw [norm_atom]
  calc
    _ ≤ exp (-6 + -(L/5)) := exp_le_exp.mpr (by nlinarith)
    _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_right exp_minus_six (exp_pos _).le

lemma little_atom {s : ℂ} {L x : ℝ} (hs : s.re = 1/2) (hx : x ≤ 1/2) :
    ‖atom s (1/5) L x‖ ≤ 3/2 * exp (-(L/5)) := by
  rw [norm_atom,hs]
  calc
    _ ≤ exp (7/20 + -(L/5)) := exp_le_exp.mpr (by linarith)
    _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_right exp_small (exp_pos _).le

lemma err_bound {s : ℂ} {r L E : ℝ} (hs : s.re = 1/2) (hr : 1/5 ≤ r)
    (h1 : ‖atom s r L (1/2)‖ ≤ E) (h2 : ‖atom s r L (1/3)‖ ≤ E) :
    ‖err s r L‖ ≤ 36*E/(35/4+s.im^2) := by
  have hp : 0 ≤ E := (norm_nonneg _).trans h1
  have hu : 35/4+s.im^2 ≤ 18*((s.re+r)^2+s.im^2) := by
    rw [hs]
    nlinarith [sq_nonneg s.im]
  have hpos : 0 < (s.re+r)^2 + s.im^2 := by nlinarith [sq_nonneg s.im]
  rw [err,norm_div,norm_denom,div_le_div_iff₀ hpos (by positivity)]
  have hn := (norm_sub_le _ _).trans (add_le_add h1 h2)
  exact (mul_le_mul hn hu (by positivity) (by positivity)).trans_eq (by ring)

theorem crit {n : ℕ} (hn : 442414 < n) (s : ℂ) (hs : s.re = 1/2) :
    ‖Box.lap (raw (log n)) s‖ ≤
      (396/25*√(n:ℝ) + 430*exp (-(log n/5))) / (35/4 + s.im^2) := by
  have hl := log_cut hn
  have hm : ‖Complex.exp (s*(log n:ℂ))‖ = √(n:ℝ) := by
    rw [Complex.norm_exp,← Source.half_log (show 0 < n by omega)]
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hs,mul_zero,sub_zero,mul_comm]
  have h1 := err_bound (L := log n) hs (le_refl (1/5:ℝ))
    (little_atom hs le_rfl) (little_atom hs (by norm_num))
  have hs' : s.re ≤ 1 := by linarith
  have h2 := err_bound hs (by norm_num : (1:ℝ)/5 ≤ 61/5)
    (big_atom hl hs' (by norm_num) le_rfl) (big_atom hl hs' (by norm_num) (by norm_num))
  rw [lap_eq s hs.ge (by linarith)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,hm,show ‖(198/25:ℂ)‖ = (198/25:ℝ) by norm_num [norm_div]]
  have ha := mul_le_mul_of_nonneg_left (mellin_critical hs) (Real.sqrt_nonneg (n:ℝ))
  have hb := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
    (by norm_num : (0:ℝ) ≤ 198/25)
  refine (add_le_add ha hb).trans ?_
  have hpos : 0 < 35/4 + s.im^2 := by positivity
  field_simp
  linarith [exp_pos (-(log (n:ℝ)/5))]

lemma atom_one (r L x : ℝ) :
    atom 1 r L x = ((exp ((1+r)*x-r*L):ℝ):ℂ) := by
  rw [atom,Complex.ofReal_exp]
  push_cast
  rfl

lemma pole_err {r L : ℝ} (hr : 1/5 ≤ r) :
    ‖err 1 r L‖ ≤ ‖atom 1 r L (1/2)‖ / (36/25) := by
  rw [err,norm_div,norm_denom]
  have h1 : ‖atom 1 r L (1/2) - atom 1 r L (1/3)‖ ≤ ‖atom 1 r L (1/2)‖ := by
    rw [atom_one,atom_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
        (exp_le_exp.mpr (by linarith))),abs_of_pos (exp_pos _)]
    exact sub_le_self _ (exp_pos _).le
  apply div_le_div₀ (norm_nonneg _) h1 (by norm_num)
  simp
  nlinarith

theorem pole {n : ℕ} (hn : 442414 < n) :
    ‖Box.lap (raw (log n)) 1 - (n:ℂ)‖ ≤ 1 := by
  have hl := log_cut hn
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : Complex.exp (1*((log (n:ℝ):ℝ):ℂ)) = (n:ℂ) := by
    rw [one_mul,← Complex.ofReal_exp,exp_log hx]; simp
  have hh : mellin 1 = 1 := by norm_num [mellin]
  rw [lap_eq _ (by norm_num) (by linarith),hm,hh,mul_one,sub_right_comm,sub_self,
    zero_sub,norm_neg,norm_mul,show ‖(198/25:ℂ)‖ = (198/25:ℝ) by norm_num [norm_div]]
  have h1 : ‖atom 1 (1/5) (log n) (1/2)‖ ≤ 2 * exp (-(log n/5)) := by
    rw [norm_atom,Complex.one_re]
    have h : exp (3/5) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.log_two_gt_d9]
    rw [show (1+1/5)*(1/2)-1/5*log n = 3/5 + -(log n/5) by ring,exp_add]
    exact mul_le_mul_of_nonneg_right h (exp_pos _).le
  have h2 := big_atom hl (by simp : (1:ℂ).re ≤ 1) (by norm_num) le_rfl
  have h3 := pole_err (L := log n) (le_refl (1/5:ℝ))
  have h4 := pole_err (L := log n) (by norm_num : (1:ℝ)/5 ≤ 61/5)
  have h5 := (norm_sub_le _ _).trans (add_le_add h3 h4)
  linarith only [h5,h1,h2,exp_neg_fifth hl]

theorem exists_kernel {n : ℕ} (hn : 442414 < n) : ∃ h, Source.Kernel n h := by
  obtain ⟨δ,hδ,hs,hsmall,happ⟩ := radius hn
  exact ⟨_,Box.kernel hn (good (log n)) hδ hs hsmall happ (pole hn) (crit hn)⟩

theorem primitive {m n : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hp : χ.IsPrimitive) (hn : 442414 < n) :
    ‖Source.rough n χ - (if m = 1 then (n:ℂ) else 0)‖ ≤
      31/10 * Real.sqrt (n:ℝ) * max 1 (Real.log (m:ℝ)) := by
  obtain ⟨_,hk⟩ := exists_kernel hn
  exact Source.primitive χ hp hn hk

end Conjectures.Goldbach.GmxRoughFifthMass.Ramp

import Conjectures.Goldbach.Ogp05Divisor.AdPMert

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

def p_local (t : ℝ) (p : G) := 1 + 2 * (cos t - 1) / N p

theorem p_model (X : ℕ) (t : ℝ) :
    model X t = ((∏ p ∈ P X, p_local t p : ℝ):ℂ) := by
  rw [model,Complex.ofReal_prod]
  refine prod_congr rfl fun p _ => ?_
  unfold p_local phase
  push_cast
  rw [Complex.cos,mul_comm Complex.I (t:ℂ),mul_comm Complex.I (-(t:ℂ))]
  ring

theorem p_local_norm (t : ℝ) {p : G} (hp : 2 ≤ N p) :
    |p_local t p| ≤ 1 := by
  have hp' : 0 < N p := by linarith
  rw [p_local,abs_le]
  constructor
  · have hh : -2 ≤ 2*(cos t-1) / N p := by
      rw [le_div_iff₀ hp']
      linarith [neg_one_le_cos t]
    linarith
  have hh : 2*(cos t-1) / N p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [cos_le_one t]) hp'.le
  linarith

theorem p_local_error {t : ℝ} (ht : |t| ≤ 1) {p : G} (hp : 2 ≤ N p) :
    |p_local t p - exp (-t^2 * (1/N p))| ≤ 2*t^4 * (1/N p) := by
  have hp' : 0 < N p := by linarith
  let u := t^2 / N p
  have hu : 0 ≤ u := by unfold u; positivity
  have ht2 : t^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hu' : u ≤ 1 := (div_le_iff₀ hp').mpr (by linarith)
  have ha : |p_local t p - (1-u)| ≤ t^4 / N p := by
    rw [show p_local t p - (1-u) = 2*(cos t-(1-t^2/2))/N p by
      unfold p_local u
      ring,abs_div,abs_mul,abs_of_pos hp',abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ hp'.le
    have h := Real.cos_bound ht
    rw [show |t|^4 = t^4 by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ t^4)]] at h
    linarith [show 0 ≤ t^4 by positivity]
  have hb : |(1-u) - exp (-u)| ≤ t^4 / N p := by
    have he : ‖-u‖ ≤ 1 := by rw [norm_neg,Real.norm_of_nonneg hu]; exact hu'
    have hh := Real.norm_exp_sub_one_sub_id_le he
    rw [Real.norm_eq_abs,norm_neg,Real.norm_of_nonneg hu] at hh
    rw [abs_sub_comm,show exp (-u) - (1-u) = exp (-u) - 1 - -u by ring]
    refine hh.trans ?_
    unfold u
    rw [div_pow,← pow_mul,show (2:ℕ)*2=4 by rfl]
    exact div_le_div_of_nonneg_left (by positivity) hp' (by nlinarith)
  rw [show -t^2 * (1/N p) = -u by unfold u; ring]
  refine (abs_sub_le _ (1-u) _).trans ?_
  exact (add_le_add ha hb).trans_eq (by ring)

theorem p_approx_sum {t : ℝ} (ht : |t| ≤ 1) (A : Finset G)
    (hA : ∀ p ∈ A, 2 ≤ N p) :
    |(∏ p ∈ A, p_local t p) - exp (-t^2 * ∑ p ∈ A, 1/N p)| ≤
      2*t^4 * ∑ p ∈ A, 1/N p := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have hp' := hA p (mem_insert_self ..)
    have hA' (q : G) (hq : q ∈ A) := hA q (mem_insert_of_mem hq)
    have hsum : 0 ≤ ∑ q ∈ A, 1/N q := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
    have he : exp (-t^2 * ∑ q ∈ A, 1/N q) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hsum)
    rw [prod_insert hp,sum_insert hp,mul_add,exp_add,mul_add,add_comm (2*t^4*(1/N p))]
    refine (abs_sub_le _ (p_local t p * exp (-t^2 * ∑ q ∈ A, 1/N q)) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (p_local_norm t hp')).trans
      (ih hA')) ((mul_le_of_le_one_right (abs_nonneg _) he).trans (p_local_error ht hp'))

theorem p_exp_gap {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x - exp y| ≤ |x-y| := by
  have haux (a b : ℝ) (ha : a ≤ 0) : exp a - exp b ≤ |a-b| := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,sub_add_cancel] at h
    have ha' := Real.exp_le_one_iff.mpr ha
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (a-b)) (exp_pos a).le
    have h₂ := mul_le_of_le_one_right (abs_nonneg (a-b)) ha'
    linarith
  exact abs_sub_le_iff.mpr ⟨haux _ _ hx,(haux _ _ hy).trans_eq (abs_sub_comm _ _)⟩

theorem p_transfer {X : ℕ} {C : ℝ}
    (hm : |(∑ p ∈ P X, 1/N p) - V X| ≤ C * log (V X))
    (hm' : (∑ p ∈ P X, 1/N p) ≤ 2 * V X)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖model X t - (exp (-(V X)*t^2):ℂ)‖ ≤
       4*t^4 * V X + t^2 * (C * log (V X)) := by
  let a := ∑ p ∈ P X, 1/N p
  have ha : 0 ≤ a := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
  have hv : 0 ≤ V X := by unfold a at ha; linarith
  have hA (p : G) (hp : p ∈ P X) : 2 ≤ N p := by
    rw [N_nat]
    exact_mod_cast gnorm_prime_ge_two (mem_gPrimaryPrimes.mp hp).1.2
  rw [p_model,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ (exp (-t^2*a)) _).trans (add_le_add ?_ ?_)
  · refine (p_approx_sum ht (P X) hA).trans ?_
    exact (mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2*t^4 by positivity)).trans_eq (by ring)
  · refine (p_exp_gap (by nlinarith [mul_nonneg (sq_nonneg t) ha])
      (by nlinarith [mul_nonneg hv (sq_nonneg t)])).trans ?_
    rw [show -t^2*a - -(V X)*t^2 = -t^2*(a-V X) by ring,abs_mul,abs_neg,
      abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg t)

theorem p_radius {v C t : ℝ} (hv : 1 ≤ v) (hc : 0 < C)
    (ht : |t| ≤ v^(-3/8:ℝ)) :
    4*t^4*v + t^2*(C*log v) ≤ (4+2*C)*v^(-1/4:ℝ) := by
  have hv' : 0 < v := by linarith
  have hl : log v ≤ 2*v^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    linarith [log_le_self (sqrt_nonneg v),log_sqrt hv'.le]
  have h2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
  have h4 := pow_le_pow_left₀ (abs_nonneg t) ht 4
  rw [sq_abs,← Real.rpow_mul_natCast hv'.le] at h2
  rw [show |t|^4 = t^4 by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ t^4)],
    ← Real.rpow_mul_natCast hv'.le] at h4
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mul_le_mul_of_nonneg_right h4 hv'.le).trans ?_
    rw [← Real.rpow_add_one hv'.ne']
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  · refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left hl hc.le)
      (mul_nonneg hc.le (log_nonneg hv)) (by positivity)).trans_eq ?_
    rw [show (-1/4:ℝ) = -3/8*(↑(2:ℕ):ℝ) + 1/2 by norm_num,Real.rpow_add hv']
    ring

theorem approx : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    |t| ≤ (V X)^(-3/8:ℝ) → ‖model X t - (exp (-(V X)*t^2):ℂ)‖ ≤ C*(V X)^(-1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := mertens
  refine ⟨4+2*C,by positivity,?_⟩
  filter_upwards [h,p_v_lim.eventually (eventually_ge_atTop 1)] with X hm hv
  intro t ht
  have ht' := ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num))
  exact (p_transfer hm.1 hm.2 ht').trans (p_radius hv hC ht)

end Dv05Aux

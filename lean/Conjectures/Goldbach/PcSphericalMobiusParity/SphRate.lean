import Conjectures.Goldbach.PcSphericalMobiusParity.SphCost

open Finset SpherePC Real
noncomputable section
namespace CheckDD

theorem rate_ok {q : ℝ} (hq : 0 < q) (hq' : q < 1) {r : ℕ}
    (hr : 15000 ≤ 2*r) (hr' : 2*r ≤ 20000) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (b h : ℕ), 100 ≤ b → 40000 ≤ h →
      q^(h/20000) + 2^h * cost r b h (gain b h) ≤
        (((2*exp (-κ*h))^2)^r)^2 := by
  let c := min 1 (-log q / 40000)
  have hq1 : log q < 0 := log_neg hq hq'
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  have hr0 : 0 < r := by omega
  let κ := c / ((2*r*2:ℕ):ℝ)
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hk,?_⟩
  intro b h hb hh
  have h1 : q^(h/20000) ≤ exp (-c*h) := by
    rw [← exp_log hq,← exp_nat_mul,exp_le_exp]
    have hi : (h:ℝ) ≤ 40000*↑(h/20000:ℕ) := by
      exact_mod_cast (show h ≤ 40000*(h/20000) by omega)
    have hu : c ≤ -log q / 40000 := min_le_right ..
    nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg h),
      mul_le_mul_of_nonneg_right hi (neg_nonneg.mpr hq1.le)]
  have h2 := (price hb hr hr' h).trans (show exp (-(h:ℝ)) ≤ exp (-c*h) by
    rw [exp_le_exp]
    nlinarith [show c ≤ 1 from min_le_left ..])
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul,← pow_mul,← pow_mul,mul_pow,← exp_nat_mul]
  have he : ((2*r*2:ℕ):ℝ) * (-κ*h) = -c*h := by
    unfold κ
    rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ (by positivity : ((2*r*2:ℕ):ℝ) ≠ 0)]
  rw [← Nat.mul_assoc,he]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (exp_pos _).le

end CheckDD

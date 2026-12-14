import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.AP
import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.APInput

/-! Lower bound for the correlation with the truncated Ramanujan model. -/

namespace HLi

open Finset Filter

namespace AP

theorem model_error_scale {x : ℝ} (hx : 10000 ≤ x) :
    20 * (x ^ 16) ^ 6 * x ^ 511 * (x ^ 405 + Real.log (x ^ 511)) ≤ x ^ 1020 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : Real.log (x ^ 511) ≤ x ^ 405 := by
    calc
      _ ≤ 511 * x := by
        rw [Real.log_pow]
        norm_num
        linarith [Real.log_le_sub_one_of_pos hx0]
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
      _ = x ^ 2 := (sq x).symm
      _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
  calc
    _ ≤ 20 * (x ^ 16) ^ 6 * x ^ 511 * (x ^ 405 + x ^ 405) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (by positivity)
    _ = 40 * x ^ 1012 := by ring
    _ ≤ x * x ^ 1012 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = x ^ 1013 := by rw [pow_succ' x 1012]
    _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)

theorem model_main_scale {x S : ℝ} (hx : 10000 ≤ x) (hs : 1 / x ≤ S) :
    x ^ 1020 + x ^ 1020 ≤ (x ^ 511) ^ 2 * S := by
  have hx0 : 0 < x := by linarith
  calc
    _ = 2 * x ^ 1020 := (two_mul _).symm
    _ ≤ x * x ^ 1020 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (x ^ 511) ^ 2 * (1 / x) := by
      rw [← mul_div_assoc, mul_one, eq_div_iff hx0.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

end AP

theorem main_eventually
    (hGRH : Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRH)
    (hser : ∀ᶠ t : ℕ in Filter.atTop, ∀ n : ℕ, 1 ≤ n → n ≤ t^1024 → Odd n → n % 3 ≠ 2 →
      1 / (t : ℝ) ≤ ∑ q ∈ Finset.Icc 1 (t^16), term q n) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ n : ℕ, 2 * (t^511)^2 < n → n ≤ t^1024 →
      Odd n → n % 3 ≠ 2 → (t : ℝ)^1020 ≤ corr (t^511) n (model (t^16)) := by
  filter_upwards [ap_eventually hGRH, hser, eventually_ge_atTop 10000]
    with t hap hs ht n hn hn' hodd hmod
  have ht1 : 1 ≤ t := by omega
  have hx : 10000 ≤ (t : ℝ) := by exact_mod_cast ht
  have hx1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht1
  have heY : (t : ℝ)^405 ≤ ((t^511 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hx1 (by norm_num)
  have hc := corr_model_bound (Y := t^511) (R := t^16) (one_le_pow₀ ht1)
    (one_le_pow₀ ht1) hn (one_le_pow₀ hx1) heY hap
  simp only [Nat.cast_pow] at hc
  have herr := (abs_le.mp (hc.trans (AP.model_error_scale hx))).1
  have hmain := AP.model_main_scale hx (hs n (by omega) hn' hodd hmod)
  linarith only [herr, hmain]

end HLi

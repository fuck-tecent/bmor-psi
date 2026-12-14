import Conjectures.Goldbach.Anon05Conditional.AcFee
import Conjectures.Goldbach.Anon05Conditional.AcUnion

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
open As05
namespace Ac05


lemma bad_le (X : ℝ) (hx : 1 ≤ X)
    (hsmall : (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/(N p)^2) ≤ (48/100:ℝ))
    (hmass : (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) ≤ 2 * log (log X)) :
    ((bad X).card : ℝ) ≤ π*X*(48/100) + 43*√X*(2 * log (log X)) := by
  have h0 := zero_le_one.trans hx
  refine (union_bad X hx).trans ?_
  refine le_trans (sum_le_sum fun p hp =>
    disk_fee h0 p (mem_gPrimaryPrimes.mp hp).1.2.ne_zero) ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity))
    (mul_le_mul_of_nonneg_left hmass (by positivity))

lemma lower_calc {X n n' d c : ℝ} (hx : 1 ≤ X) (hl : 10000 ≤ log X)
    (hs : log X ^ 2 ≤ √X)
    (hc : d ≤ c+n+n'+2) (hd : |d-π*X| ≤ 10*√X + 33)
    (hn : n ≤ π*X*(48/100) + 43*√X*(2 * log (log X))) (hn' : n' ≤ n+100*√X) :
    X / 100 ≤ c := by
  have hx0 := zero_le_one.trans hx
  have hs0 := sqrt_nonneg X
  have hs1 := one_le_sqrt.mpr hx
  have hll := log_le_sub_one_of_pos (by linarith : 0 < log X)
  have he : (172 * log (log X) + 150) * √X ≤ X / 20 := by
    have hg : 172 * log (log X) + 150 ≤ √X / 20 := by nlinarith
    refine (mul_le_mul_of_nonneg_right hg hs0).trans_eq ?_
    rw [div_mul_eq_mul_div,mul_self_sqrt hx0]
  linarith [(abs_le.mp hd).1,mul_le_mul_of_nonneg_right Real.pi_gt_three.le hx0]

theorem density (hc : ∀ X : ℕ, (∑ p ∈ gPrimaryPrimes X, 1/(N p)^2) ≤ (48/100:ℝ)) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ)/100 ≤ ((T X).card : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually p_mass,log_bound 2,
    tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually
      (eventually_ge_atTop 10000)), eventually_ge_atTop (1:ℕ)] with X hm hs hl hx
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  exact lower_calc hx' hl hs (cover X) (disk_count (by positivity))
    (bad_le _ hx' (hc _) hm) (shift_bad _ hx')

end Ac05

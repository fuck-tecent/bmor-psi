import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.SeriesArith
import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.SeriesBound

/-!
The finite Euler product stays above 2 / t. The square-root moment
bounds its truncation error by 1 / t, uniformly for admissible targets.
-/
namespace HLi

open Finset Filter
open scoped Classical

private lemma product_to_sum {t A B S : ℝ} (ht : 1 ≤ t)
    (hA : 0 ≤ A) (hB : B ≤ t / 2) (hAB : 1 ≤ A * B)
    (hE : t^2 * |A - S| ≤ B) : 1 / t ≤ S := by
  have ht0 : 0 < t := by linarith only [ht]
  have hmain : 2 / t ≤ A := by
    apply (div_le_iff₀ ht0).mpr
    linarith only [hAB, mul_le_mul_of_nonneg_left hB hA]
  have htail : |A - S| ≤ 1 / t := by
    apply (le_div_iff₀ ht0).mpr
    apply (mul_le_mul_iff_right₀ ht0).mp
    linarith only [hE, hB, ht0]
  linarith only [hmain, (le_abs_self (A - S)).trans htail, show 2 / t = 1 / t + 1 / t by ring]

theorem series_main :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ t^1024 → Odd n → n % 3 ≠ 2 →
      1 / (t:ℝ) ≤ ∑ q ∈ Icc 1 (t^16), term q n := by
  filter_upwards [prod_buffer_small, eventually_ge_atTop 1] with t hbuf ht n hn hnt ho h3
  let F := (t^16).factorial.primeFactors
  have hp : ∀ p ∈ F, Nat.Prime p := fun _ hh => Nat.prime_of_mem_primeFactors hh
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hs : (t:ℝ)^2 ≤ Real.sqrt ((↑(t^16 : ℕ)):ℝ) := by
    rw [Nat.cast_pow]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht1 (by decide)
  refine product_to_sum (A := ∏ p ∈ F, (1 + term p n)) ht1 ?_
    (hbuf n hn hnt ho h3 F hp) ?_ ?_
  · refine prod_nonneg fun p h => ?_
    linarith only [(term_prime_bounds (hp p h) ho h3).1]
  · rw [← prod_mul_distrib]
    calc
      (1 : ℝ) = ∏ _p ∈ F, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun p h => buffer_pair (hp p h) ho h3)
  · refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
      ((series_tail (t^16) n).trans ?_)
    refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
    unfold buffer
    linarith only [mul_nonneg (Real.sqrt_nonneg (p:ℝ)) (abs_nonneg (term p n))]

end HLi

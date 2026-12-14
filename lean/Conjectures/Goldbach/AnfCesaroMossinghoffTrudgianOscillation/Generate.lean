import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
# Exponential generating sums for the Goldbach error

The elementary bound on the coefficients suffices for convergence away from zero.
The exact generating identity is obtained by taking two absolutely convergent
Cauchy products, first with the prime sum itself and then with the geometric series.
-/

noncomputable section

open Set ArithmeticFunction
namespace CesOsc

theorem err_zero : err 0 = 0 := by
  simp [err]

namespace Generate

private theorem mangoldt_le {k n : ℕ} (h : k ≤ n) : vonMangoldt k ≤ (n : ℝ) :=
  vonMangoldt_le_log.trans ((Real.log_le_self (Nat.cast_nonneg k)).trans
    (Nat.cast_le.mpr h))

private theorem goldCount_nonneg (n : ℕ) : 0 ≤ goldCount n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

private theorem goldCount_le {k n : ℕ} (hk : k ≤ n) : goldCount k ≤ (n : ℝ)^3 := by
  calc
    goldCount k ≤ ∑ _ ∈ Finset.Icc 1 k, (n : ℝ) * n := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul (mangoldt_le ((Finset.mem_Icc.mp hi).2.trans hk))
        (mangoldt_le ((Nat.sub_le k i).trans hk)) vonMangoldt_nonneg (Nat.cast_nonneg n)
    _ = (k : ℝ) * (n * n) := by simp [Nat.card_Icc]
    _ ≤ (n : ℝ) * (n * n) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
    _ = (n : ℝ)^3 := by ring

end Generate

theorem abs_err_le (n : ℕ) : |err n| ≤ (n : ℝ)^4 := by
  refine abs_sub_le_of_nonneg_of_le
    (Finset.sum_nonneg fun k _ => Generate.goldCount_nonneg k) ?_ (by positivity) ?_
  · calc
      ∑ k ∈ Finset.Icc 1 n, goldCount k ≤ ∑ _ ∈ Finset.Icc 1 n, (n : ℝ)^3 :=
        Finset.sum_le_sum fun _ hk => Generate.goldCount_le (Finset.mem_Icc.mp hk).2
      _ = (n : ℝ)^4 := by simp [Nat.card_Icc, pow_succ']
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (half_le_self (sq_nonneg (n : ℝ))).trans (pow_le_pow_right₀ h (by decide))

theorem summable_pow_exp_neg (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (n : ℝ)^k * Real.exp (-(n : ℝ) * t)) := by
  simpa only [neg_mul, mul_comm t] using Real.summable_pow_mul_exp_neg_nat_mul k ht

theorem summable_P {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => vonMangoldt n * Real.exp (-(n : ℝ) * t)) := by
  refine (summable_pow_exp_neg 1 ht).of_nonneg_of_le
    (fun _ => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le) fun n => ?_
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (Generate.mangoldt_le le_rfl) (Real.exp_pos _).le

theorem summable_abs_U {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => |err n| * Real.exp (-(n : ℝ) * t)) :=
  (summable_pow_exp_neg 4 ht).of_nonneg_of_le (fun _ => by positivity)
    fun n => mul_le_mul_of_nonneg_right (abs_err_le n) (Real.exp_pos _).le

theorem summable_U {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => err n * Real.exp (-(n : ℝ) * t)) := by
  refine (summable_abs_U ht).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem P_nonneg (t : ℝ) : 0 ≤ P t :=
  tsum_nonneg fun _ => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le

namespace Generate

/-- On a neighborhood of a positive point, domination follows by halving that point. -/
private theorem continuousOn_exp_sum (f : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 < t → Summable (fun n : ℕ => f n * Real.exp (-(n : ℝ) * t))) :
    ContinuousOn (fun t : ℝ => ∑' n : ℕ, f n * Real.exp (-(n : ℝ) * t)) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hc : ContinuousOn (fun u : ℝ => ∑' n : ℕ, f n * Real.exp (-(n : ℝ) * u)) (Ioi (t / 2)) := by
    refine continuousOn_tsum (fun n => by fun_prop) (h (t / 2) (half_pos ht')).norm ?_
    intro n u hu
    simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (Real.exp_monotone
      (mul_le_mul_of_nonpos_left (le_of_lt hu) (neg_nonpos.mpr (Nat.cast_nonneg n)))) (norm_nonneg _)
  exact (hc.continuousAt (Ioi_mem_nhds (half_lt_self ht'))).continuousWithinAt

end Generate

theorem continuousOn_P : ContinuousOn P (Ioi 0) :=
  Generate.continuousOn_exp_sum vonMangoldt fun _ ht => summable_P ht

theorem continuousOn_U : ContinuousOn U (Ioi 0) :=
  Generate.continuousOn_exp_sum err fun _ ht => summable_U ht

theorem continuousOn_D : ContinuousOn D (Ioi 0) :=
  continuousOn_P.sub (continuousOn_const.div continuousOn_id fun _ ht => ne_of_gt ht)

namespace Generate

/-- The coefficient at zero of the first factor vanishes, so each convolution
can be written using the same interval as in the definition of the error. -/
private theorem hasSum_cauchy {a b : ℕ → ℝ} {t x y : ℝ} (h0 : a 0 = 0)
    (ha : HasSum (fun n : ℕ => a n * Real.exp (-(n : ℝ) * t)) x)
    (hb : HasSum (fun n : ℕ => b n * Real.exp (-(n : ℝ) * t)) y) :
    HasSum (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, a k * b (n - k)) *
      Real.exp (-(n : ℝ) * t)) (x * y) := by
  have hp := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq, hb.tsum_eq] at hp
  refine hp.congr_fun fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  · intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hk
    have hk0 : k = 0 := by omega
    rw [hk0, h0, zero_mul, zero_mul]
  · intro k hk
    have he : Real.exp (-(n : ℝ) * t) =
        Real.exp (-(k : ℝ) * t) * Real.exp (-((n - k : ℕ) : ℝ) * t) := by
      rw [← Real.exp_add, Nat.cast_sub (Finset.mem_Icc.mp hk).2]
      congr 1
      ring
    rw [he]
    ring

private theorem norm_exp_neg_lt_one {t : ℝ} (ht : 0 < t) : ‖Real.exp (-t)‖ < 1 := by
  rwa [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff, neg_lt_zero]

private theorem hasSum_partial_goldCount {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, goldCount k) * Real.exp (-(n : ℝ) * t))
      ((P t)^2 / (1 - Real.exp (-t))) := by
  have hc : HasSum (fun n : ℕ => goldCount n * Real.exp (-(n : ℝ) * t)) ((P t)^2) := by
    rw [sq]
    exact hasSum_cauchy ArithmeticFunction.map_zero (summable_P ht).hasSum (summable_P ht).hasSum
  have hg : HasSum (fun n : ℕ => 1 * Real.exp (-(n : ℝ) * t)) (1 - Real.exp (-t))⁻¹ := by
    refine (hasSum_geometric_of_norm_lt_one (norm_exp_neg_lt_one ht)).congr_fun fun n => ?_
    rw [one_mul, neg_mul, ← mul_neg, Real.exp_nat_mul]
  rw [div_eq_mul_inv]
  simpa only [mul_one] using hasSum_cauchy (a := goldCount) (b := fun _ => 1)
    (by simp [goldCount]) hc hg

private theorem hasSum_sq_half_exp {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (n : ℝ)^2 / 2 * Real.exp (-(n : ℝ) * t))
      (Real.exp (-t) * (1 + Real.exp (-t)) / (2 * (1 - Real.exp (-t))^3)) := by
  rw [mul_comm (2 : ℝ), ← div_div]
  refine ((hasSum_sq_mul_geometric_of_norm_lt_one (norm_exp_neg_lt_one ht)).div_const 2).congr_fun
    fun n => ?_
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  ring

end Generate

theorem tsum_sq_half_exp {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (n : ℝ)^2 / 2 * Real.exp (-(n : ℝ) * t)) =
      Real.exp (-t) * (1 + Real.exp (-t)) / (2 * (1 - Real.exp (-t))^3) :=
  (Generate.hasSum_sq_half_exp ht).tsum_eq

theorem U_eq {t : ℝ} (ht : 0 < t) :
    U t = (P t)^2 / (1 - Real.exp (-t)) -
      Real.exp (-t) * (1 + Real.exp (-t)) / (2 * (1 - Real.exp (-t))^3) := by
  have hs := (Generate.hasSum_partial_goldCount ht).sub (Generate.hasSum_sq_half_exp ht)
  simpa only [U, err, sub_mul] using hs.tsum_eq

end CesOsc

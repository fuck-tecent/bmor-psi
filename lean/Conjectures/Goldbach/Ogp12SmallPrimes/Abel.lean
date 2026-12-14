import Conjectures.Goldbach.Ogp12SmallPrimes.Boundary
import Conjectures.Goldbach.Ogp12SmallPrimes.Local

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux

open Finset Filter ArithmeticFunction MeasureTheory
noncomputable section

def kernel (t : ℝ) := 1 / (t * Real.log t ^ 2)

def discrepancy (b : ℕ) (y : ℝ) (q c : ℕ) :=
  |((primes b y q c).card : ℝ) / 2 - density b q c * integral b y|

variable {b : ℕ} {y t : ℝ}

lemma kernel_continuous (hy : 3 ≤ y) : ContinuousOn kernel (Set.uIcc 3 y) := by
  rw [Set.uIcc_of_le hy]
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
    (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne'))).continuousWithinAt

lemma primes_filter (hb : 1 ≤ b) (ht : 0 ≤ t) (hty : t ≤ y) (q c : ℕ) :
    (primes b y q c).filter (fun z => (value b z : ℝ) ≤ t) = primes b t q c := by
  ext z
  rw [mem_filter]
  constructor
  · rintro ⟨hz, hn⟩
    obtain ⟨hz, hp⟩ := mem_filter.mp hz
    obtain ⟨hu, _, hc⟩ := (mem_box hb).mp hz
    exact mem_filter.mpr ⟨(mem_box hb).mpr ⟨hu, Nat.le_floor hn, hc⟩, hp⟩
  · intro hz
    exact ⟨primes_mono hb hty hz,
      (Nat.le_floor_iff ht).mp ((mem_box hb).mp (mem_filter.mp hz).1).2.1⟩

theorem card_abel (hb : 1 ≤ b) (hy : 4 ≤ y) (q c : ℕ) :
    ((primes b y q c).card : ℝ) = primeLog b y q c / Real.log y +
      ∫ t in (3 : ℝ)..y, primeLog b t q c * kernel t := by
  let S := primes b y q c
  let weight (z : ℕ × ℤ) := vonMangoldt (value b z)
  let term (z : ℕ × ℤ) (t : ℝ) := if (value b z : ℝ) ≤ t then weight z else 0
  have h3 : 3 ≤ y := by linarith
  have hi (z : ℕ × ℤ) (_ : z ∈ S) : IntervalIntegrable (fun t => term z t * kernel t) volume 3 y := by
    have hmono : Monotone (term z) := by
      intro s t hst
      unfold term
      split
      next hs => rw [ite_eq_left (hs.trans hst)]
      next => split <;> first | exact le_rfl | exact vonMangoldt_nonneg
    exact hmono.intervalIntegrable.mul_continuousOn (kernel_continuous h3)
  have he (z : ℕ × ℤ) (hz : z ∈ S) : (1 : ℝ) = weight z / Real.log y +
      ∫ t in (3 : ℝ)..y, term z t * kernel t := by
    obtain ⟨hbox, hu, hn⟩ := mem_filter.mp hz
    have hlow : (3 : ℝ) ≤ value b z := by
      exact_mod_cast (by have := (prime_value (b := b) hu).2; omega : 3 ≤ value b z)
    have hhigh : (value b z : ℝ) ≤ y :=
      (Nat.le_floor_iff (by linarith : 0 ≤ y)).mp ((mem_box hb).mp hbox).2.1
    have hlog := Real.log_pos (by linarith : 1 < (value b z : ℝ))
    have hfactor : (∫ t in (3 : ℝ)..y, term z t * kernel t) = weight z *
        ∫ t in (3 : ℝ)..y, (if (value b z : ℝ) ≤ t then 1 / (t * Real.log t ^ 2) else 0) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      unfold term kernel; split <;> ring
    rw [hfactor, Gaussian.indicator_inv_log_integral (by norm_num) hlow hhigh,
      show weight z = Real.log (value b z) from vonMangoldt_apply_prime hn, mul_sub,
      mul_one_div_cancel hlog.ne', mul_one_div]
    ring
  have hs : ((primes b y q c).card : ℝ) = ∑ _z ∈ S, (1 : ℝ) := by simp [S]
  rw [hs, sum_congr rfl he, sum_add_distrib, ← sum_div, ← intervalIntegral.integral_finsetSum hi]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le h3] at ht
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [← sum_mul]
  unfold term S
  rw [← sum_filter, primes_filter hb ht0 ht.2]
  rfl

theorem model_abel (b q c : ℕ) (hy : 4 ≤ y) :
    2 * (density b q c * integral b y) = model b y q c / Real.log y +
      ∫ t in (3 : ℝ)..y, model b t q c * kernel t := by
  rw [integral_scale, show 2 * (density b q c * (Gaussian.primeIntegral y / Real.sqrt b)) =
    scale b q c * (2 * Gaussian.primeIntegral y) by unfold scale; ring,
    Gaussian.two_mul_primeIntegral_eq hy, mul_add, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold model kernel; ring

theorem discrepancy_le (hb : 1 ≤ b) {B : ℝ} (hB : 0 ≤ B) (q c : ℕ)
    (he : ∀ t : ℝ, 0 ≤ t → t ≤ y → error b t q c ≤ B) : discrepancy b y q c ≤ B := by
  by_cases hy : 4 ≤ y
  · have h3 : 3 ≤ y := by linarith
    have hlog := Real.log_pos (by linarith : 1 < y)
    have hcont := kernel_continuous h3
    have hcount : IntervalIntegrable (fun t => primeLog b t q c * kernel t) volume 3 y :=
      (primeLog_mono hb q c).intervalIntegrable.mul_continuousOn hcont
    have hmain : IntervalIntegrable (fun t => model b t q c * kernel t) volume 3 y :=
      (Gaussian.unweightedIntegral_mono.intervalIntegrable.const_mul (scale b q c)).mul_continuousOn hcont
    have hi : |(∫ t in (3 : ℝ)..y, primeLog b t q c * kernel t) -
        ∫ t in (3 : ℝ)..y, model b t q c * kernel t| ≤ B * ∫ t in (3 : ℝ)..y, kernel t := by
      rw [← intervalIntegral.integral_sub hcount hmain, ← intervalIntegral.integral_const_mul,
        ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le h3 ?_ (hcont.intervalIntegrable.const_mul B)
      filter_upwards with t ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hk : 0 ≤ kernel t := by unfold kernel; positivity
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_right (he t ht0 ht.2) hk
    have hbound : |((primes b y q c).card : ℝ) - 2 * (density b q c * integral b y)| ≤ B := by
      rw [card_abel hb hy, model_abel b q c hy, add_sub_add_comm, ← sub_div]
      refine (abs_add_le _ _).trans ((add_le_add (b := B / Real.log y) ?_ hi).trans ?_)
      · rw [abs_div, abs_of_pos hlog]
        exact div_le_div_of_nonneg_right (he y (by linarith) le_rfl) hlog.le
      · rw [div_eq_mul_one_div, ← mul_add]
        unfold kernel
        rw [← Gaussian.inv_log_eq_integral (by norm_num : (1 : ℝ) < 3) h3]
        exact mul_le_of_le_one_right hB (one_div_le_one_div_of_le zero_lt_one
          Gaussian.one_le_log_three |>.trans_eq (by norm_num))
    unfold discrepancy
    rw [abs_le] at hbound ⊢
    constructor <;> linarith
  · have hi : integral b y = 0 := by
      unfold integral
      have hz : ∀ u ∈ Set.Ici (2 : ℝ), ∀ v : ℝ,
          ¬ (3 ≤ ((1 : ℕ) : ℝ) * u ^ 2 + b * v ^ 2 ∧ ((1 : ℕ) : ℝ) * u ^ 2 + b * v ^ 2 ≤ y) := by
        intro u hu v hv
        have h := hv.2
        rw [Nat.cast_one, one_mul] at h
        nlinarith [Set.mem_Ici.mp hu, show 0 ≤ (b : ℝ) * v ^ 2 by positivity]
      refine div_eq_zero_iff.mpr (Or.inl ?_)
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      exact integral_eq_zero_of_ae (Eventually.of_forall fun v => ite_eq_right (hz u hu v))
    simpa only [discrepancy, hi, primes_empty hb (not_le.mp hy), card_empty, Nat.cast_zero,
      zero_div, mul_zero, sub_zero, abs_zero] using hB

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux

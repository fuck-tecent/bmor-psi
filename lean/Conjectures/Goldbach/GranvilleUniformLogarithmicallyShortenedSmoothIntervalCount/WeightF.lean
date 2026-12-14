import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Core
import Conjectures.Goldbach.GranvilleDivisorCountPrimeMultiplicity

/-!
Multiplicative weights and their harmonic sums. The divisor estimate is the
community theorem GranvilleDivisorCountPrimeMultiplicity, cast to the reals.
-/

open Finset
namespace Slim

theorem F_pos (k n : ℕ) : 0 < F k n := by
  unfold F
  positivity

theorem F_nonneg (k n : ℕ) : 0 ≤ F k n := (F_pos k n).le

theorem F_le_one (k n : ℕ) : F k n ≤ 1 := by
  unfold F
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem F_one (k : ℕ) : F k 1 = 1 := by
  simp [F]

theorem F_prime (k : ℕ) {p : ℕ} (hp : p.Prime) : F k p = ((2 : ℝ) ^ k)⁻¹ := by
  rw [F, ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp, mul_one]

theorem F_mul (k : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    F k (a * b) = F k a * F k b := by
  unfold F
  rw [ArithmeticFunction.cardFactors_mul ha.ne' hb.ne', mul_add, pow_add, mul_inv]

theorem tau_le {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) ≤ 2 ^ ArithmeticFunction.cardFactors n := by
  exact_mod_cast Conjectures.Goldbach.GranvilleDivisorCountPrimeMultiplicity n hn

theorem harm_nonneg (k X : ℕ) : 0 ≤ harm k X :=
  sum_nonneg fun n _ => div_nonneg (F_nonneg k n) (Nat.cast_nonneg n)

theorem harm_mono (k : ℕ) {X Y : ℕ} (h : X ≤ Y) : harm k X ≤ harm k Y :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
    (fun n _ _ => div_nonneg (F_nonneg k n) (Nat.cast_nonneg n))

theorem one_le_harm (k : ℕ) {X : ℕ} (hX : 1 ≤ X) : 1 ≤ harm k X := by
  calc
    1 = harm k 1 := by simp [harm, F_one]
    _ ≤ harm k X := harm_mono k hX

theorem sum_F_le (k X : ℕ) : (∑ n ∈ Icc 1 X, F k n) ≤ X * harm k X := by
  rw [harm, mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn, hnX⟩ := mem_Icc.mp hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← mul_div_assoc, le_div_iff₀ hn', mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnX) (F_nonneg k n)

end Slim

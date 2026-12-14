import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.FourierPT

/-! Cubic Fourier perturbations controlled by two fourth moments and one second moment. -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators ComplexConjugate

private lemma cubic_difference_bound (a b : ℂ) :
    ‖a ^ 2 * conj a - b ^ 2 * conj b‖ ≤
      19 / 2 * ‖a - b‖ ^ 2 + 2 / 27 * ‖a‖ ^ 4 + 7 / 32 * ‖b‖ ^ 4 := by
  calc
    _ = ‖a ^ 2 * conj (a - b) + (a - b) * (a + b) * conj b‖ := by
      rw [map_sub]
      congr 1
      ring
    _ ≤ ‖a ^ 2 * conj (a - b)‖ + ‖(a - b) * (a + b) * conj b‖ := norm_add_le _ _
    _ ≤ ‖a‖ ^ 2 * ‖a - b‖ + ‖a - b‖ * (‖a‖ + ‖b‖) * ‖b‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_conj]
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := by
      nlinarith only [sq_nonneg (9 * ‖a - b‖ - ‖a‖ ^ 2),
        sq_nonneg (4 * ‖a - b‖ - ‖b‖ ^ 2),
        mul_nonneg (norm_nonneg (a - b)) (sq_nonneg (2 * ‖a‖ - 3 * ‖b‖))]

theorem hat_T_sub_l1 {q : ℕ} [NeZero q] {f d : ZMod q → ℝ}
    (hf : energy f ≤ 2^4) (hg : energy (f-d) ≤ 3^4)
    (hd : (𝔼 z, d z ^ 2) ≤ 1) :
    (∑ ξ, ‖hat (T (f-d)-T f) ξ‖) ≤ 19 := by
  calc
    _ ≤ ∑ ξ, (19 / 2 * ‖hat d ξ‖ ^ 2 + 2 / 27 * ‖hat (f-d) ξ‖ ^ 4 +
        7 / 32 * ‖hat f ξ‖ ^ 4) := by
      refine sum_le_sum fun ξ _ => ?_
      rw [hat_sub, hat_T, hat_T]
      have h := cubic_difference_bound (hat (f-d) ξ) (hat f ξ)
      rw [show hat (f-d) ξ - hat f ξ = -hat d ξ by
        rw [hat_sub, sub_right_comm, sub_self, zero_sub], norm_neg] at h
      exact h
    _ ≤ 19 := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        parseval, ← energy_eq, ← energy_eq]
      linarith only [hf, hg, hd]

end ShortAP

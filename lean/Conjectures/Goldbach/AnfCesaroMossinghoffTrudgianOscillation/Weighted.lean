import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.WeightedDefs
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxChebyshev

/-!
Exactness of the integer accumulators for the Borwein weights, and
propagation of a uniform complex error on the input powers.
-/

namespace CesOsc.Weighted

open Fixed ZetaApprox

private theorem prefix_eq (n d o : ℕ) (F : ℕ → Pair) (m : ℕ) :
    (loop n d o F m).1 = coeffPrefix n m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [loop, coeffPrefix, nextPrefix, ih]

private theorem accumulate_eq (n j k : ℕ) (x : Pair) (q : Quad) :
    value k (accumulate j (S k) (weight n j) x q) =
      value k q + (sweight n j : ℂ) * cv k (S k) x := by
  by_cases hj : j % 2 = 0
  · have he : Even j := Nat.even_iff.mpr hj
    rw [sweight, he.neg_one_pow, one_mul]
    apply Complex.ext <;> simp [value, accumulate, hj, v, Complex.mul_re, Complex.mul_im] <;> ring
  · have ho : Odd j := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp hj)
    rw [sweight, ho.neg_one_pow, neg_one_mul]
    apply Complex.ext <;> simp [value, accumulate, hj, v, Complex.mul_re, Complex.mul_im] <;> ring

private theorem loop_eq (n k : ℕ) (F : ℕ → Pair) (m : ℕ) :
    value k (loop n (denom n) (S k) F m).2 =
      ∑ j ∈ Finset.range m, (sweight n j : ℂ) * cv k (S k) (F (j + 1)) := by
  induction m with
  | zero => apply Complex.ext <;> simp [loop, value, v]
  | succ m ih =>
    rw [loop, Finset.sum_range_succ, ← ih]
    simp only [prefix_eq]
    exact accumulate_eq n m k _ _

theorem total_eq (n k : ℕ) (F : ℕ → Pair) :
    value k (total n k F) =
      ∑ j ∈ Finset.range n, (sweight n j : ℂ) * cv k (S k) (F (j + 1)) :=
  loop_eq n k F n

theorem total_error_of_le (n k : ℕ) (F : ℕ → Pair) (s : ℂ) {e : ℝ}
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ n → ‖(j : ℂ) ^ (-s) - cv k (S k) (F j)‖ ≤ e) :
    ‖approx n s - value k (total n k F)‖ ≤ (n : ℝ) * denom n * e := by
  rw [total_eq, approx, ← Finset.sum_sub_distrib, mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  rw [show (n : ℝ) * (denom n * e : ℝ) = (Finset.range n).card • (denom n * e : ℝ) by
    rw [Finset.card_range, nsmul_eq_mul]]
  apply Finset.sum_le_card_nsmul
  intro j hj
  have h := hF (j + 1) (Nat.succ_pos j) (Finset.mem_range.mp hj)
  rw [Nat.cast_add, Nat.cast_one] at h
  have hw : ‖(sweight n j : ℂ)‖ ≤ (denom n : ℝ) := by
    simp only [sweight, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    exact_mod_cast weight_le n j
  rw [← mul_sub, norm_mul]
  exact mul_le_mul hw h (norm_nonneg _) (Nat.cast_nonneg _)

theorem total_error (n k : ℕ) (F : ℕ → Pair) (u : ℝ)
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ‖(j : ℂ) ^ (-rho u) - cv k (S k) (F j)‖ ≤ (2 : ℝ) ^ 290 / S k) :
    ‖approx n (rho u) - value k (total n k F)‖ ≤
      (n : ℝ) * denom n * 2 ^ 290 / S k := by
  rw [mul_div_assoc]
  exact total_error_of_le n k F (rho u) hF

end CesOsc.Weighted

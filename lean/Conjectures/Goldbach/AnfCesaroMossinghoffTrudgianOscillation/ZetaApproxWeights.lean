import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxChebyshev

/-!
The denominator is the value of the Chebyshev polynomial at three. The alternating
running sums realize polynomial division by the linear factor of the eta kernel.
-/

namespace CesOsc.ZetaApprox

open Polynomial Polynomial.Chebyshev

theorem denom_eval (n : ℕ) : (denom n : ℝ) = (T ℝ (n : ℤ)).eval 3 := by
  have h := coeff_eval n 1
  norm_num at h
  rw [denom, prefix_sum]
  push_cast
  exact h

theorem denom_step (n : ℕ) : denom (n + 2) + denom n = 6 * denom (n + 1) := by
  have h : (denom (n + 2) : ℝ) + denom n = 6 * denom (n + 1) := by
    rw [denom_eval, denom_eval, denom_eval]
    push_cast
    rw [T_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    ring
  exact_mod_cast h

theorem denom_triple (n : ℕ) : 3 * denom n ≤ denom (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 3 * denom (n + 1) ≤ denom (n + 2)
    have h := denom_step n
    omega

theorem denom_lower (n : ℕ) : 2 ^ (5 * (n / 2)) ≤ 2 * denom n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 =>
    have h := denom_lower (n + 1)
    have h' := denom_step n
    have h'' : denom (n + 3) + denom (n + 1) = 6 * denom (n + 2) := denom_step (n + 1)
    have h₃ := denom_triple n
    rw [show (n + 3) / 2 = (n + 1) / 2 + 1 by omega, mul_add, mul_one, pow_add]
    omega

theorem sweight_cast (n j : ℕ) (hj : j ≤ n) :
    (sweight n j : ℝ) =
      (-1 : ℝ) ^ j * ((denom n : ℝ) - (coeffPrefix n j).2) := by
  have h : (coeffPrefix n j).2 ≤ denom n := prefix_mono n hj
  rw [sweight, weight]
  push_cast [Nat.cast_sub h]
  rfl

private theorem kernel_telescoping (n : ℕ) (x : ℝ) :
    (1 + x) * (∑ j ∈ Finset.range n, (sweight n j : ℝ) * x ^ j) =
      (denom n : ℝ) - ∑ k ∈ Finset.range (n + 1), (coeff n k : ℝ) * (-x) ^ k := by
  let F (k : ℕ) := ((denom n : ℝ) - (coeffPrefix n k).2) * (-x) ^ k
  have h (j : ℕ) (hj : j ∈ Finset.range n) :
      (1 + x) * ((sweight n j : ℝ) * x ^ j) =
      F j - F (j + 1) - (coeff n (j + 1) : ℝ) * (-x) ^ (j + 1) := by
    dsimp [F]
    rw [prefix_succ, sweight_cast n j (Finset.mem_range.mp hj).le,
      Nat.cast_add, pow_succ, neg_eq_neg_one_mul x, mul_pow]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl h, Finset.sum_sub_distrib,
    Finset.sum_range_sub', Finset.sum_range_succ' _ n]
  have h0 : F 0 = (denom n : ℝ) - 1 := by simp [F, coeffPrefix]
  have hn : F n = 0 := by simp [F, denom]
  rw [h0, hn, pow_zero, mul_one, show coeff n 0 = 1 by simp [coeff, coeffPrefix],
    Nat.cast_one]
  ring

theorem kernel_eq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (denom n : ℝ) * (x / (1 + x)) -
        ∑ j ∈ Finset.range n, (sweight n j : ℝ) * x ^ (j + 1) =
      x / (1 + x) * ∑ k ∈ Finset.range (n + 1), (coeff n k : ℝ) * (-x) ^ k := by
  have hx' : 1 + x ≠ 0 := by positivity
  simp_rw [pow_succ, ← mul_assoc, ← Finset.sum_mul]
  field_simp
  linear_combination -x * kernel_telescoping n x

end CesOsc.ZetaApprox

import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxDefs

/-!
Integer arithmetic for Borwein's approximation. We identify the recursively computed
coefficients with the integral Taylor coefficients of the Chebyshev polynomial,
using Mathlib's recurrence for its iterated derivatives at one.
-/

namespace CesOsc.ZetaApprox

theorem coeff_succ (n k : ℕ) :
    coeff n (k + 1) = coeff n k * (2 * (n - k) * (n + k)) / ((k + 1) * (2 * k + 1)) := by
  rw [coeff, coeffPrefix]
  rfl

theorem prefix_succ (n k : ℕ) :
    (coeffPrefix n (k + 1)).2 = (coeffPrefix n k).2 + coeff n (k + 1) := by
  rw [coeff, coeffPrefix]

theorem prefix_sum (n k : ℕ) :
    (coeffPrefix n k).2 = ∑ i ∈ Finset.range (k + 1), coeff n i := by
  induction k with
  | zero => simp [coeff, coeffPrefix]
  | succ k ih => rw [prefix_succ, ih, Finset.sum_range_succ _ (k + 1)]

theorem prefix_mono (n : ℕ) : Monotone (fun k => (coeffPrefix n k).2) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (prefix_succ n k).symm ▸ Nat.le_add_right _ _

theorem denom_pos (n : ℕ) : 0 < denom n := by
  have h := prefix_mono n (Nat.zero_le n)
  simpa [coeffPrefix, denom, Nat.succ_le_iff] using h

theorem weight_le (n j : ℕ) : weight n j ≤ denom n := Nat.sub_le ..

open Polynomial Polynomial.Chebyshev

private theorem taylor_recurrence (n k : ℕ) :
    (taylor (1 : ℤ) (T ℤ n)).coeff (k + 1) * (((k : ℤ) + 1) * (2 * k + 1)) =
    (taylor (1 : ℤ) (T ℤ n)).coeff k * ((n : ℤ) ^ 2 - k ^ 2) := by
  have h := iterate_derivative_T_eval_one_recurrence (R := ℤ) n k
  rw [← factorial_smul_hasseDeriv, ← factorial_smul_hasseDeriv] at h
  simp only [LinearMap.smul_apply, eval_smul] at h
  simp only [nsmul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.cast_id] at h
  rw [taylor_coeff, taylor_coeff]
  apply mul_left_cancel₀ (show (k.factorial : ℤ) ≠ 0 by positivity)
  linear_combination h

theorem coeff_eq (n k : ℕ) (hk : k ≤ n) :
    (coeff n k : ℤ) = (taylor (1 : ℤ) (T ℤ n)).coeff k * 2 ^ k := by
  induction k with
  | zero => simp [coeff, coeffPrefix, taylor_coeff_zero, T_eval_one]
  | succ k ih =>
    rw [coeff_succ, Int.natCast_ediv]
    apply Int.ediv_eq_of_eq_mul_left (by positivity)
    push_cast [Nat.cast_sub (show k ≤ n by omega)]
    rw [ih (by omega)]
    linear_combination -(2 : ℤ) ^ (k + 1) * taylor_recurrence n k

theorem coeff_eval (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (coeff n k : ℝ) * x ^ k =
      (T ℝ (n : ℤ)).eval (2 * x + 1) := by
  have h := eval₂_eq_sum_range (p := taylor (1 : ℤ) (T ℤ n)) (Int.castRingHom ℝ) (2 * x)
  rw [eval₂_eq_eval_map, map_taylor, map_one, map_T, taylor_eval,
    natDegree_taylor, natDegree_T, Int.natAbs_natCast] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he := congrArg ((↑) : ℤ → ℝ) (coeff_eq n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  push_cast at he
  rw [he, Int.coe_castRingHom, mul_pow, mul_assoc]

theorem coeff_abs_le_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |∑ k ∈ Finset.range (n + 1), (coeff n k : ℝ) * (-x) ^ k| ≤ 1 := by
  rw [coeff_eval]
  by_cases hn : n = 0
  · simp [hn]
  exact (abs_eval_T_real_le_one_iff (by exact_mod_cast hn : (n : ℤ) ≠ 0) _).mp
    (abs_le.mpr ⟨by linarith, by linarith⟩)

end CesOsc.ZetaApprox

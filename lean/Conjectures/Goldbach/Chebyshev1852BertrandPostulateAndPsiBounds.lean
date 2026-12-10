import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic
open Finset ArithmeticFunction
theorem Conjectures.Goldbach.Chebyshev1852BertrandPostulateAndPsiBounds : (letI := Classical.propDecidable;
(∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n) ∧
(∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
  ∀ N : ℕ, 2 ≤ N →
    c1 * (N : ℝ) ≤ Finset.sum (Finset.Icc 1 N) (fun n => ArithmeticFunction.vonMangoldt n) ∧
    Finset.sum (Finset.Icc 1 N) (fun n => ArithmeticFunction.vonMangoldt n) ≤ c2 * (N : ℝ))) := by
  classical
  constructor
  · intro n hn
    exact Nat.exists_prime_lt_and_le_two_mul n (by omega)
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log 2 / 7, Real.log 4 + 4, by positivity, by positivity, ?_⟩
    intro N hN
    have hsum : Chebyshev.psi N = ∑ n ∈ Icc 1 N, vonMangoldt n := by
      simp [Chebyshev.psi, ← Icc_add_one_left_eq_Ioc]
    refine ⟨?_, hsum ▸ Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)⟩
    by_cases h : 7 ≤ N
    · rw [← hsum]
      exact (mul_le_mul_of_nonneg_right (by linarith : Real.log 2 / 7 ≤ Real.log 2)
        (Nat.cast_nonneg N)).trans (by simpa [mul_comm] using Chebyshev.psi_ge_of_seven_le h)
    · have hn : (N:ℝ) ≤ 7 := by exact_mod_cast (by omega : N ≤ 7)
      have two : (2:ℕ) ∈ Icc 1 N := mem_Icc.mpr ⟨by decide,hN⟩
      have hh := single_le_sum (f:=fun n:ℕ => vonMangoldt n) (fun _ _ => vonMangoldt_nonneg) two
      rw [vonMangoldt_apply_prime Nat.prime_two] at hh
      push_cast at hh
      exact (le_trans (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ Real.log 2 / 7))
        (by linarith : Real.log 2 / 7 * 7 ≤ Real.log 2)).trans hh


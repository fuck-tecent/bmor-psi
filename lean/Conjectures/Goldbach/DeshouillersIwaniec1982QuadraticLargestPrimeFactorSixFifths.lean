import Mathlib
import Conjectures.QuadraticPrimes.LpfBaseline

private theorem compare_exponents (n p a b : ℕ) (e : ℝ)
    (hn : 1 ≤ n) (hb : 0 < b) (he : e * b ≤ a) (h : n ^ a < p ^ b) :
    (n : ℝ) ^ e < (p : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply (Real.rpow_lt_rpow_iff (by positivity) (by positivity) hb').mp
  rw [← Real.rpow_mul (by positivity)]
  calc
    (n : ℝ) ^ (e * b) ≤ (n : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' he
    _ < (p : ℝ) ^ (b : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast h

theorem Conjectures.Goldbach.DeshouillersIwaniec1982QuadraticLargestPrimeFactorSixFifths : (letI := Classical.propDecidable;
∀ (M : ℕ), ∃ (n p : ℕ),
  M < n ∧ Nat.Prime p ∧ (p ∣ (n ^ 2 + 1)) ∧
  ((n : ℝ) ^ ((6 : ℝ) / 5)) < (p : ℝ)) := by
  intro M
  obtain ⟨n, p, hn, hp, hdvd, hpow⟩ := Conjectures.QuadraticPrimes.LpfBaseline M
  refine ⟨n, p, hn, hp, hdvd, ?_⟩
  exact compare_exponents n p 1323 1000 (6 / 5) (by omega) (by decide) (by norm_num) hpow

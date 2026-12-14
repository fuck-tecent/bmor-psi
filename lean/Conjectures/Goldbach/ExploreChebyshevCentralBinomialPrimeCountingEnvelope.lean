import Mathlib

theorem Conjectures.Goldbach.ExploreChebyshevCentralBinomialPrimeCountingEnvelope : (letI := Classical.propDecidable;
∀ n : ℕ, 1 ≤ n → ((4 : ℝ) ^ n / (2 * (n : ℝ) + 1) ≤ (Nat.choose (2 * n) n : ℝ) ∧ (Nat.choose (2 * n) n : ℝ) ≤ (4 : ℝ) ^ n) ∧ ((n : ℝ) * Real.log 4 - Real.log (2 * (n : ℝ) + 1) ≤ Real.log (Nat.choose (2 * n) n : ℝ) ∧ Real.log (Nat.choose (2 * n) n : ℝ) ≤ (n : ℝ) * Real.log 4)) := by
  intro n hn
  have hC : (Nat.choose (2*n) n : ℝ) = (Nat.centralBinom n : ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
  have hupper : (Nat.choose (2*n) n : ℝ) ≤ (4:ℝ)^n := by
    rw [hC]
    exact_mod_cast Nat.centralBinom_le_four_pow n
  have hpos : (0:ℝ) < (Nat.choose (2*n) n : ℝ) := by
    rw [hC]
    exact_mod_cast Nat.centralBinom_pos n
  have hlower : (4:ℝ)^n / (2*(n:ℝ)+1) ≤ (Nat.choose (2*n) n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> norm_num [Nat.choose]
    · have h1 : (4:ℕ)^n < n * Nat.centralBinom n := Nat.four_pow_lt_mul_centralBinom n h
      have h2 : (4:ℝ)^n < (n:ℝ) * (Nat.centralBinom n : ℝ) := by
        have h2' : ((4:ℕ)^n : ℝ) < (n:ℝ) * (Nat.centralBinom n : ℝ) := by exact_mod_cast h1
        simpa using h2'
      have hC4 : (n:ℝ) ≤ 2*(n:ℝ)+1 := by linarith
      have h3 : (n:ℝ) * (Nat.centralBinom n : ℝ) ≤ (2*(n:ℝ)+1) * (Nat.centralBinom n : ℝ) :=
        mul_le_mul_of_nonneg_right hC4 (by positivity)
      rw [hC]
      have h7 : (4:ℝ)^n < (2*(n:ℝ)+1) * (Nat.centralBinom n : ℝ) := by linarith
      have h8 : (2*(n:ℝ)+1) * (Nat.centralBinom n : ℝ) = (Nat.centralBinom n : ℝ) * (2*(n:ℝ)+1) := by ring
      linarith
  exact ⟨⟨hlower, hupper⟩, by
    constructor
    · have hposdiv : (0:ℝ) < (4:ℝ)^n / (2*(n:ℝ)+1) := by positivity
      have hlog := Real.log_le_log hposdiv hlower
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog
      have : Real.log (4:ℝ) * (n:ℝ) = (n:ℝ) * Real.log 4 := by ring
      linarith [hlog, this]
    · have hlog := Real.log_le_log hpos hupper
      rw [Real.log_pow] at hlog
      linarith [hlog]⟩

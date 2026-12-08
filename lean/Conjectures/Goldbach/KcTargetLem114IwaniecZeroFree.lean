import Mathlib
import Main

theorem Conjectures.Goldbach.KcTargetLem114IwaniecZeroFree : (∀ q : ℕ, 1 < q → ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  ∀ (t σ : ℝ), (t ≠ 0 ∨ ∃ a : ZMod q, (χ a).im ≠ 0) →
    1 - 1 / (4 * (10 : ℝ) ^ 4 * (Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) +
      (Real.log ((q : ℝ) * (|t| + 3)) * Real.log (2 * Real.log ((q : ℝ) * (|t| + 3)))) ^ ((3 : ℝ) / 4))) < σ →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) := by
  intro q hq _ χ hprim t σ _ hσ
  have hnon : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
    omega
  have hprod_ge : (2 : ℝ) ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
    obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    have hp₀_mem : p₀ ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, by omega⟩
    have hnat : 2 ≤ ∏ p ∈ q.primeFactors, p := by
      have hsplit := Finset.mul_prod_erase q.primeFactors (fun p => p) hp₀_mem
      have hge1 : 1 ≤ ∏ p ∈ q.primeFactors.erase p₀, p :=
        Finset.one_le_prod fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_le
      have hp0_two : 2 ≤ p₀ := hp₀_prime.two_le
      have hmul : p₀ * 1 ≤ p₀ * ∏ p ∈ q.primeFactors.erase p₀, p :=
        Nat.mul_le_mul_left p₀ hge1
      rw [mul_one, hsplit] at hmul
      omega
    have hcast : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast hnat
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlt := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlt
  have hlog_d : (1 / 2 : ℝ) < Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hprod_ge)
  have hqt : (6 : ℝ) ≤ (q : ℝ) * (|t| + 3) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have ht3 : (3 : ℝ) ≤ |t| + 3 := by linarith [abs_nonneg t]
    nlinarith
  have hl_pos : (1 : ℝ) < Real.log ((q : ℝ) * (|t| + 3)) := by
    have hexp : Real.exp 1 < (q : ℝ) * (|t| + 3) := by linarith [Real.exp_one_lt_d9]
    have hlt := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at hlt
  have h2l : (1 : ℝ) < 2 * Real.log ((q : ℝ) * (|t| + 3)) := by linarith
  have hlog2l : (0 : ℝ) < Real.log (2 * Real.log ((q : ℝ) * (|t| + 3))) := Real.log_pos h2l
  have hrpow_nn : (0 : ℝ) ≤ (Real.log ((q : ℝ) * (|t| + 3)) * Real.log (2 * Real.log ((q : ℝ) * (|t| + 3)))) ^ ((3 : ℝ) / 4) :=
    Real.rpow_nonneg (mul_nonneg (by linarith) hlog2l.le) _
  have hdenom : (2 : ℝ) < 4 * (10 : ℝ) ^ 4 * (Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) +
      (Real.log ((q : ℝ) * (|t| + 3)) * Real.log (2 * Real.log ((q : ℝ) * (|t| + 3)))) ^ ((3 : ℝ) / 4)) := by
    nlinarith
  have hdiv : 1 / (4 * (10 : ℝ) ^ 4 * (Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) +
      (Real.log ((q : ℝ) * (|t| + 3)) * Real.log (2 * Real.log ((q : ℝ) * (|t| + 3)))) ^ ((3 : ℝ) / 4))) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) hdenom
  have hre : 1 / 2 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  exact LFunction_ne_zero_of_half_lt_re q χ ((σ : ℂ) + (t : ℂ) * Complex.I) hre (Or.inl hnon)

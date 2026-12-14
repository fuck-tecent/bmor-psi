import Mathlib

theorem Conjectures.Goldbach.PortQuadraticSmallPrimeEndpoint : (by
  classical
  exact
    ∀ (primes : Finset ℕ) (N : ℕ) (z : ℝ), 0 < N → 0 ≤ z →
      (∀ p ∈ primes, p.Prime ∧ p < N ∧ (p : ℝ) ≤ z) →
      (∑ p ∈ primes, Real.log (p : ℝ) * ((p : ℝ) / N) * (1 - (p : ℝ) / N)) ≤
        Real.log (N : ℝ) * z ^ 2 / (N : ℝ)) := by
  intro primes N z hN hz hp
  have hc : (primes.card : ℝ) ≤ z := by
    have hs : primes ⊆ Finset.Icc 1 ⌊z⌋₊ := by
      intro p h
      obtain ⟨hpr, _, hle⟩ := hp p h
      exact Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor hle⟩
    have h := Finset.card_le_card hs
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact le_trans (by exact_mod_cast h : (primes.card : ℝ) ≤ ⌊z⌋₊) (Nat.floor_le hz)
  have hl := Real.log_natCast_nonneg N
  calc
    _ ≤ ∑ _p ∈ primes, Real.log N * (z / N) := by
      refine Finset.sum_le_sum fun p h => ?_
      obtain ⟨hpr, hlt, hle⟩ := hp p h
      have hn := Real.log_natCast_nonneg p
      refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans ?_
      have hpos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      exact mul_le_mul (Real.log_le_log hpos (by exact_mod_cast hlt.le))
        (div_le_div_of_nonneg_right hle (by positivity)) (by positivity) hl
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

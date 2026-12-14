import Mathlib

theorem Conjectures.Goldbach.ExploreNaguraShellsToGoldbachComplementLocalization :
(letI := Classical.propDecidable;
∀ (N k : ℕ) (δ : ℝ) (p : ℕ → ℕ), 1 ≤ N → 1 ≤ k → 0 < δ → (1 + δ) ^ k ≤ 2 → (∀ j : ℕ, j < k → (N : ℝ) * (1 + δ) ^ j < (p j : ℝ) ∧ (p j : ℝ) ≤ (N : ℝ) * (1 + δ) ^ (j + 1)) → (∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ < k → p j₁ < p j₂ ∧ 2 * N - p j₂ < 2 * N - p j₁) ∧ (∀ j : ℕ, j < k → p j ≤ 2 * N ∧ 2 * N - p j < N)) := by
  intro N k d p hN hk hd hpow h
  have hc1 : (1:ℝ) < 1 + d := by linarith
  have hc1le : (1:ℝ) ≤ 1 + d := le_of_lt hc1
  have hNnonneg : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hpowle : ∀ j : ℕ, j ≤ k → (1 + d) ^ j ≤ (1 + d) ^ k :=
    fun j hj => pow_le_pow_right₀ hc1le hj
  have hp_le : ∀ j : ℕ, j < k → p j ≤ 2 * N := by
    intro j hj
    have h1 := h j hj
    have hstep : (N:ℝ) * (1 + d) ^ (j + 1) ≤ (N:ℝ) * (1 + d) ^ k :=
      mul_le_mul_of_nonneg_left (hpowle (j+1) (by omega)) hNnonneg
    have h2 : (N:ℝ) * (1 + d) ^ k ≤ (N:ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hpow hNnonneg
    have : (p j : ℝ) ≤ 2 * N := by
      calc (p j : ℝ) ≤ (N:ℝ) * (1 + d) ^ (j + 1) := h1.2
        _ ≤ (N:ℝ) * (1 + d) ^ k := hstep
        _ ≤ (N:ℝ) * 2 := h2
        _ = 2 * N := by ring
    exact_mod_cast this
  have hp_gt : ∀ j : ℕ, j < k → N < p j := by
    intro j hj
    have h1 := h j hj
    have hge : (N:ℝ) * 1 ≤ (N:ℝ) * (1 + d) ^ j :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hc1le) hNnonneg
    have hNr : (N:ℝ) ≤ (N:ℝ) * (1 + d) ^ j := by simpa using hge
    have : (N:ℝ) < (p j : ℝ) := lt_of_le_of_lt hNr h1.1
    exact_mod_cast this
  constructor
  · intro j1 j2 hj hj2
    have h1 := h j1 (by omega)
    have h2 := h j2 (by omega)
    have hmono : (p j1 : ℝ) < (p j2 : ℝ) := by
      calc (p j1 : ℝ) ≤ (N:ℝ) * (1 + d) ^ (j1 + 1) := h1.2
        _ ≤ (N:ℝ) * (1 + d) ^ j2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc1le (by omega)) hNnonneg
        _ < (p j2 : ℝ) := h2.1
    have hpj : p j1 < p j2 := by exact_mod_cast hmono
    have hp2le := hp_le j2 (by omega)
    refine ⟨hpj, by omega⟩
  · intro j hj
    exact ⟨hp_le j hj, by have := hp_gt j hj; have := hp_le j hj; omega⟩

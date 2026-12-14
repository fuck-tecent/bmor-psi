import Mathlib

theorem Conjectures.Goldbach.ExploreVinogradovBilinearMinorArcL2ToL4Interpolation : (by
  classical
  exact ∀ (A : Finset ℕ) (f : ℕ → ℝ) (M E₂ : ℝ) (k : ℕ), 1 ≤ k → 0 ≤ M →
    (∀ α ∈ A, 0 ≤ f α ∧ f α ≤ M) → Finset.sum A (fun α => (f α) ^ 2) ≤ E₂ →
    Finset.sum A (fun α => (f α) ^ (2 * k)) ≤ M ^ (2 * k - 2) * E₂) := by
  intro A f M E₂ k hk hM hf hE
  have hMnn : 0 ≤ M ^ (2 * k - 2) := pow_nonneg hM _
  have hterm : ∀ α ∈ A, (f α) ^ (2 * k) ≤ M ^ (2 * k - 2) * (f α) ^ 2 := by
    intro α hα
    obtain ⟨h0, hle⟩ := hf α hα
    have h1 : (f α) ^ (2 * k - 2) ≤ M ^ (2 * k - 2) := pow_le_pow_left₀ h0 hle _
    have h2 : (f α) ^ (2 * k) = (f α) ^ (2 * k - 2) * (f α) ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg (f α))
  calc Finset.sum A (fun α => (f α) ^ (2 * k))
      ≤ Finset.sum A (fun α => M ^ (2 * k - 2) * (f α) ^ 2) := Finset.sum_le_sum hterm
    _ = M ^ (2 * k - 2) * Finset.sum A (fun α => (f α) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ M ^ (2 * k - 2) * E₂ := mul_le_mul_of_nonneg_left hE hMnn

import Mathlib

theorem Conjectures.Goldbach.Anon02Length : (by
  classical
  exact
    ∀ (X u d k : ℕ) (f : ℕ → ℂ), 1 ≤ u → 0 < d → 0 < k → u+(k-1)*d ≤ X → (∀ n, ‖f n‖ ≤ 1) → ∀ Y : ℝ, 0 < Y → (X : ℝ)/Y ≤ ‖∑ i ∈ Finset.range k, f (u+i*d)‖ → (X : ℝ)/Y ≤ k) := by
  intro X u d k f hu hd hk hX hf Y hY h
  have htri : ‖∑ i ∈ Finset.range k, f (u+i*d)‖ ≤ (k : ℝ) := by
    have h1 : ‖∑ i ∈ Finset.range k, f (u+i*d)‖ ≤
        ∑ i ∈ Finset.range k, ‖f (u+i*d)‖ := norm_sum_le (Finset.range k) _
    have h2 : ∑ i ∈ Finset.range k, ‖f (u+i*d)‖ ≤ ∑ i ∈ Finset.range k, (1 : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact hf (u + i * d)
    have h3 : ∑ i ∈ Finset.range k, (1 : ℝ) = (k : ℝ) := by simp
    calc ‖∑ i ∈ Finset.range k, f (u+i*d)‖ ≤ ∑ i ∈ Finset.range k, ‖f (u+i*d)‖ := h1
      _ ≤ ∑ i ∈ Finset.range k, (1 : ℝ) := h2
      _ = (k : ℝ) := h3
  exact le_trans h htri

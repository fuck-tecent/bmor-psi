import Mathlib
theorem Conjectures.Goldbach.Anon02Step : (by
  classical
  exact
    ∀ (X u d k : ℕ) (f : ℕ → ℂ), 1 ≤ u → 0 < d → 0 < k → u+(k-1)*d ≤ X → (∀ n, ‖f n‖ ≤ 1) → ∀ Y : ℝ, 0 < Y → 2*Y ≤ X → (X : ℝ)/Y ≤ ‖∑ i ∈ Finset.range k, f (u+i*d)‖ → (d : ℝ) ≤ 2*Y) := by
  intro X u d k f hu hd hk hX hf Y hY h2Y hsum
  have hbound : ‖∑ i ∈ Finset.range k, f (u+i*d)‖ ≤ (k : ℝ) := by
    calc ‖∑ i ∈ Finset.range k, f (u+i*d)‖
        ≤ ∑ i ∈ Finset.range k, ‖f (u+i*d)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range k, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hf _
      _ = (k : ℝ) := by simp
  have hXY : (X : ℝ) / Y ≤ (k : ℝ) := le_trans hsum hbound
  have hXk : (X : ℝ) ≤ (k : ℝ) * Y := by
    rw [div_le_iff₀ hY] at hXY
    linarith
  have hkne : k ≠ 1 := by
    intro h
    have h1 : (X : ℝ) ≤ Y := by
      have h2 := hXk
      rw [h] at h2
      simpa using h2
    linarith
  have hk2 : 2 ≤ k := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) * (d : ℝ) ≤ (X : ℝ) := by
    have h1 : ((u + (k - 1) * d : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have h2 : ((u + (k - 1) * d : ℕ) : ℝ) = (u : ℝ) + ((k - 1 : ℕ) : ℝ) * (d : ℝ) := by
      push_cast
      ring
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := by positivity
    linarith
  have hk1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ k - 1 := by omega
    exact_mod_cast h1
  have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have h1 : ((k - 1 : ℕ) : ℝ) = ((k : ℕ) : ℝ) - ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
    simpa using h1
  have hkle : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    rw [hkcast]
    have h1 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hstep : ((k - 1 : ℕ) : ℝ) * (d : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (2 * Y) := by
    have h3 : ((k - 1 : ℕ) : ℝ) * (d : ℝ) ≤ (k : ℝ) * Y := le_trans hcast hXk
    nlinarith
  exact le_of_mul_le_mul_left hstep hk1pos

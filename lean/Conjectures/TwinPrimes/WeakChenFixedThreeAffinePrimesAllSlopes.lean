import Mathlib

theorem Conjectures.TwinPrimes.WeakChenFixedThreeAffinePrimesAllSlopes : ((∀ T : ℕ, ∃ q : ℕ, T < q ∧ q.Prime ∧ (3*q-2).Prime) →
  ∀ a : ℝ, 1 < a → ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧
    3 ≤ q ∧ p+2=3*q ∧ (3 : ℝ) ≤ (q : ℝ)^(a-1)) := by
  intro h a ha B
  have ha1 : 0 < a - 1 := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈(3 : ℝ) ^ (a - 1)⁻¹⌉₊ := ⟨_, rfl⟩
  obtain ⟨q, hqT, hq, h3q⟩ := h (B + 3 + c)
  refine ⟨3 * q - 2, q, ?_, h3q, hq, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · have hcq : c ≤ q := by omega
    have hcq' : (c : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcq
    have hle : (3 : ℝ) ^ (a - 1)⁻¹ ≤ (c : ℝ) := by
      rw [hc]
      exact Nat.le_ceil _
    have hx : (3 : ℝ) ^ (a - 1)⁻¹ ≤ (q : ℝ) := le_trans hle hcq'
    calc (3 : ℝ) = ((3 : ℝ) ^ (a - 1)⁻¹) ^ (a - 1) :=
          (Real.rpow_inv_rpow (by norm_num) ha1.ne').symm
      _ ≤ (q : ℝ) ^ (a - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hx ha1.le

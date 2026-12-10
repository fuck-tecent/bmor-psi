import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25

theorem Conjectures.Cuts.Taskdc28c3d4c3ae7427b0133676 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  have hP := @Conjectures.Cuts.Taska27ac046d59fdce26986bd25
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 h8
  have h4' : ¬Odd (x1 / (2 : ℕ)) := by
    obtain ⟨k, hk⟩ := h4
    exact Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
  have h12 : x3 ≤ (10 : ℕ) ^ (12 : ℕ) := le_trans h8 (by norm_num)
  exact hP x1 x2 x3 h1 h2 h3 h4' h5 h6 h7 h12 h8

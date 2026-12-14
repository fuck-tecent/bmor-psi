import Mathlib

theorem Conjectures.Goldbach.SynthB51Freiman3kMinus4VsCauchyDavenportRegime : (letI := Classical.propDecidable;
∀ (a s : ℕ), 3 ≤ a → 2 * a - 1 ≤ s → s ≤ 3 * a - 4 →
  let K : ℝ := (s : ℝ) / (a : ℝ)
  ((3 * a - 4) - (2 * a - 1) = a - 3) ∧
  (2 - (1 : ℝ) / (a : ℝ) ≤ K) ∧
  (K ≤ 3 - (4 : ℝ) / (a : ℝ)) ∧
  1 < K ∧ K < 3) := by
  intro a s ha h1 h2
  show ((3 * a - 4) - (2 * a - 1) = a - 3) ∧
    (2 - (1 : ℝ) / (a : ℝ) ≤ (s : ℝ) / (a : ℝ)) ∧
    ((s : ℝ) / (a : ℝ) ≤ 3 - (4 : ℝ) / (a : ℝ)) ∧
    1 < (s : ℝ) / (a : ℝ) ∧ (s : ℝ) / (a : ℝ) < 3
  have h1n : 2 * a ≤ s + 1 := by omega
  have h2n : s + 4 ≤ 3 * a := by omega
  have h1R : (2 : ℝ) * (a : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast h1n
  have h2R : (s : ℝ) + 4 ≤ 3 * (a : ℝ) := by exact_mod_cast h2n
  have ha3R : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haR : (0 : ℝ) < (a : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ haR]
    linarith
  · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ haR]
    linarith
  · rw [lt_div_iff₀ haR]
    linarith
  · rw [div_lt_iff₀ haR]
    linarith

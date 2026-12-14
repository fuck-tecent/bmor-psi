import Mathlib

theorem Conjectures.Goldbach.SynthB52BurgessRStepExponentOptimization : (letI := Classical.propDecidable;
∀ (r : ℕ), 1 ≤ r →
  let alpha : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) / (4 * (n : ℝ))
  let s : ℕ → ℝ := fun n => ((n : ℝ) - 1) / (4 * (n : ℝ) ^ (2 : ℕ))
  (alpha r = 1 / 4 + 1 / (4 * (r : ℝ))) ∧
  (alpha (r + 1) < alpha r) ∧
  ((1 : ℝ) / 16 - s r = ((r : ℝ) - 2) ^ (2 : ℕ) / (16 * (r : ℝ) ^ (2 : ℕ))) ∧
  (s r ≤ 1 / 16) ∧
  (s r = 1 / 16 ↔ r = 2) ∧
  ((1 : ℝ) / 4 - s 2 = 3 / 16)) := by
  intro r hr alpha s
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrne : (r : ℝ) ≠ 0 := hr0.ne'
  have hid : (1 : ℝ) / 16 - s r = ((r : ℝ) - 2) ^ (2 : ℕ) / (16 * (r : ℝ) ^ (2 : ℕ)) := by
    show (1 : ℝ) / 16 - ((r : ℝ) - 1) / (4 * (r : ℝ) ^ (2 : ℕ))
      = ((r : ℝ) - 2) ^ (2 : ℕ) / (16 * (r : ℝ) ^ (2 : ℕ))
    field_simp <;> ring
  have hnn : 0 ≤ ((r : ℝ) - 2) ^ (2 : ℕ) / (16 * (r : ℝ) ^ (2 : ℕ)) := by positivity
  refine ⟨?_, ?_, hid, by linarith, ?_, ?_⟩
  · show ((r + 1 : ℕ) : ℝ) / (4 * (r : ℝ)) = 1 / 4 + 1 / (4 * (r : ℝ))
    push_cast
    field_simp <;> ring
  · show ((r + 1 + 1 : ℕ) : ℝ) / (4 * ((r + 1 : ℕ) : ℝ)) < ((r + 1 : ℕ) : ℝ) / (4 * (r : ℝ))
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · constructor
    · intro h
      have h0 : ((r : ℝ) - 2) ^ (2 : ℕ) / (16 * (r : ℝ) ^ (2 : ℕ)) = 0 := by
        rw [← hid, h]
        norm_num
      rcases (div_eq_zero_iff.mp h0) with h1 | h1
      · have h2 : (r : ℝ) - 2 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
        exact_mod_cast (by linarith : (r : ℝ) = 2)
      · have : (0 : ℝ) < 16 * (r : ℝ) ^ (2 : ℕ) := by positivity
        linarith
    · intro h
      subst h
      show (((2 : ℕ) : ℝ) - 1) / (4 * ((2 : ℕ) : ℝ) ^ (2 : ℕ)) = 1 / 16
      norm_num
  · show (1 : ℝ) / 4 - (((2 : ℕ) : ℝ) - 1) / (4 * ((2 : ℕ) : ℝ) ^ (2 : ℕ)) = 3 / 16
    norm_num

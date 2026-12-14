import Mathlib

theorem Conjectures.Goldbach.AgfRealParametricThreeMultipleNarrowSignLock : (by
  classical
  exact ∀ m : ℕ, 1 ≤ m →
    (¬ ∃ z : Zsqrtd (3 * (m : ℤ)), z.norm = -1) ∧
    (¬ ∃ z : Zsqrtd (3 * (m : ℤ)), z.norm = 2)) := by
  classical
  intro m hm
  constructor
  · rintro ⟨z, hz⟩
    have hno : ∀ x : ZMod 3, x ^ 2 ≠ -1 := by
      first
        | decide
        | (intro x; fin_cases x <;> decide)
    have h2 : ((z.re : ZMod 3)) ^ 2 = -1 := by
      have h3z : (3 : ZMod 3) = 0 := by decide
      have h3 : ((z.re * z.re - (3 * (m : ℤ)) * z.im * z.im : ℤ) : ZMod 3) = -1 := by
        rw [← Zsqrtd.norm_def, hz]
        norm_num
      push_cast at h3
      simpa [h3z, pow_two] using h3
    exact hno z.re h2
  · rintro ⟨z, hz⟩
    have hno : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by
      first
        | decide
        | (intro x; fin_cases x <;> decide)
    have h2 : ((z.re : ZMod 3)) ^ 2 = 2 := by
      have h3z : (3 : ZMod 3) = 0 := by decide
      have h3 : ((z.re * z.re - (3 * (m : ℤ)) * z.im * z.im : ℤ) : ZMod 3) = 2 := by
        rw [← Zsqrtd.norm_def, hz]
        norm_num
      push_cast at h3
      simpa [h3z, pow_two] using h3
    exact hno z.re h2

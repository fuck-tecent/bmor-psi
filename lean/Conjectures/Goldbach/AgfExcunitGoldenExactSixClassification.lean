import Mathlib

theorem Conjectures.Goldbach.AgfExcunitGoldenExactSixClassification : (by
  classical
  exact ∀ u : QuadraticAlgebra ℤ 1 1,
    (IsUnit u ∧ IsUnit (1 - u)) ↔
      (u = ⟨-1, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨1, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨2, -1⟩)) := by
  intro u
  have hN : ∀ x : QuadraticAlgebra ℤ 1 1, IsUnit x ↔
      (x.re * x.re + x.re * x.im - x.im * x.im = 1 ∨
        x.re * x.re + x.re * x.im - x.im * x.im = -1) := by
    intro x
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff, QuadraticAlgebra.norm_def]
    simp only [one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hN] at h1 h2
    obtain ⟨a, b⟩ := u
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one] at h1 h2
    have hd : (1 - a) * (1 - a) + (1 - a) * (0 - b) - (0 - b) * (0 - b) =
        a * a + a * b - b * b + (1 - 2 * a - b) := by ring
    rw [hd] at h2
    have hc : b = 1 - 2 * a ∨ b = 3 - 2 * a ∨ b = -1 - 2 * a := by
      rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> omega
    have hb : -1 ≤ a ∧ a ≤ 2 := by
      rcases hc with rfl | rfl | rfl <;> rcases h1 with h1 | h1 <;> constructor <;> nlinarith
    obtain ⟨hb1, hb2⟩ := hb
    rcases hc with rfl | rfl | rfl <;> interval_cases a <;> first | (norm_num at h1; done) | norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨(hN _).2 ?_, (hN _).2 ?_⟩ <;>
      norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

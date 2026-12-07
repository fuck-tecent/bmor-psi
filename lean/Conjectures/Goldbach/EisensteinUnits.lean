import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.EisensteinUnits : (by
    classical
    exact ∀ z : QuadraticAlgebra ℤ (-1) 1, IsUnit z ↔
      z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨-1, 1⟩ ∨ z = ⟨1, -1⟩) := by
  rintro ⟨a, b⟩
  have hnorm : (⟨a, b⟩ : QuadraticAlgebra ℤ (-1) 1).norm = a ^ 2 + a * b + b ^ 2 := by
    simp [QuadraticAlgebra.norm_def]
    ring
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hnorm, Int.isUnit_iff]
  constructor
  · intro h
    have hnonneg : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
      nlinarith only [sq_nonneg (2 * a + b), sq_nonneg b]
    have hn : a ^ 2 + a * b + b ^ 2 = 1 := by omega
    have ha : a ^ 2 < 4 := by nlinarith only [sq_nonneg (a + 2 * b), hn]
    have hb : b ^ 2 < 4 := by nlinarith only [sq_nonneg (2 * a + b), hn]
    have habs : |a| < 2 := by
      by_contra! hlarge
      have hs := mul_nonneg (show 0 ≤ |a| - 2 by omega) (show 0 ≤ |a| + 2 by positivity)
      rw [← sq_abs a] at ha
      nlinarith only [hs, ha]
    have hbabs : |b| < 2 := by
      by_contra! hlarge
      have hs := mul_nonneg (show 0 ≤ |b| - 2 by omega) (show 0 ≤ |b| + 2 by positivity)
      rw [← sq_abs b] at hb
      nlinarith only [hs, hb]
    have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by have := abs_lt.mp habs; omega
    have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by have := abs_lt.mp hbabs; omega
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      norm_num at hn <;> simp_all [QuadraticAlgebra.ext_iff]
  · intro h
    left
    rcases h with h | h | h | h | h | h <;>
      simp only [QuadraticAlgebra.ext_iff] at h <;>
      rcases h with ⟨rfl, rfl⟩ <;> norm_num

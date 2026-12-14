import Mathlib

theorem Conjectures.Goldbach.LiuSmoothAconvolution : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    ∀ W, Small W → ∀ y : ℝ, 2≤y → D W y=0) := by
  intro Good Small D _J W hw y hy

  have hz (x : ℝ) (hx : 1 ≤ x) : W x = 0 := by
    by_contra h
    exact (hw.2 (subset_tsupport W h)).2.not_ge hx
  unfold D
  rw [intervalIntegral.integral_of_le (by linarith)]
  apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
  intro u _
  by_cases hu : 1 ≤ u
  · rw [hz u hu, zero_mul]
  rw [hz (y-u) (by linarith),star_zero,mul_zero]

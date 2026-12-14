import Mathlib

theorem Conjectures.Goldbach.LiuPcAshift : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ ⊤ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    ∀ W, Small W → ∀ y : ℝ, 1≤y → J W y=0) := by
  intro Good Small D J W hw y hy
  unfold J
  apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  have ht : W (u+y) = 0 := by
    by_contra h
    have hh := hw.2 (subset_tsupport W h)
    change 0 < u at hu
    linarith [hh.2]
  rw [ht,zero_mul]

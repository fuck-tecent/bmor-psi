import Mathlib

theorem Conjectures.Goldbach.LiuPcAconvolution : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ ⊤ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    ∀ W, Small W → ∀ y : ℝ, 2≤y → D W y=0) := by
  intro Good Small D J W hW y hy
  have hz (x : ℝ) (hx : 1 ≤ x) : W x = 0 := by
    by_contra h
    exact (not_lt_of_ge hx) (hW.2 (subset_tsupport W (show x ∈ Function.support W from h))).2
  have hfun : (fun u : ℝ => W u * star (W (y-u))) = fun _ => 0 := by
    funext u
    rcases le_total 1 u with hu | hu
    · rw [hz u hu, zero_mul]
    · rw [hz (y-u) (by linarith), star_zero, mul_zero]
  unfold D
  rw [hfun]
  simp

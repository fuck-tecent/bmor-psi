import Mathlib

theorem Conjectures.Goldbach.LiuSmoothAshift : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    ∀ W, Small W → ∀ y : ℝ, 1≤y → J W y=0) := by
  dsimp only
  intro W hW y hy
  have hsub : tsupport W ⊆ Set.Ioo 0 1 := hW.2
  change ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u) = 0
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun u hu => ?_)
  have hu0 : 0 < u := hu
  have hz : W (u + y) = 0 := by
    by_contra hne
    have hm : u + y ∈ tsupport W := subset_closure hne
    have h2 : u + y < 1 := (hsub hm).2
    linarith
  rw [hz, zero_mul]

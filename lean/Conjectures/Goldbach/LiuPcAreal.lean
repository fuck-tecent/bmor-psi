import Mathlib

theorem Conjectures.Goldbach.LiuPcAreal : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ ⊤ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    ∀ W, Good W → ∀ y : ℝ, 0<y → (D W y).im=0) := by
  intro Good Small D J W hW y hy
  show (∫ u in (0:ℝ)..y, W u * star (W (y-u))).im = 0
  have h1 : (∫ u in (0:ℝ)..y, W (y - u) * star (W (y - (y - u)))) = ∫ u in (0:ℝ)..y, W u * star (W (y-u)) := by
    have := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := y) (fun u => W u * star (W (y-u))) y
    simpa using this
  have h2 : (∫ u in (0:ℝ)..y, W (y - u) * star (W (y - (y - u)))) = (starRingEnd ℂ) (∫ u in (0:ℝ)..y, W u * star (W (y-u))) := by
    rw [intervalIntegral.integral_of_le hy.le, intervalIntegral.integral_of_le hy.le, ← integral_conj]
    congr 1
    funext u
    simp only [sub_sub_cancel, map_mul]
    rw [Complex.star_def, Complex.conj_conj, mul_comm]
  rw [h1] at h2
  exact Complex.conj_eq_iff_im.mp h2.symm

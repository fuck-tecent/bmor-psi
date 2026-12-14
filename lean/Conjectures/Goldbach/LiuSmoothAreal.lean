import Mathlib

theorem Conjectures.Goldbach.LiuSmoothAreal : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    ∀ W, Good W → ∀ y : ℝ, 0<y → (D W y).im=0) := by
  intro Good Small D _J W _hw y _hy
  have hs : star (D W y) = D W y := by
    unfold D
    have he := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := y)
      (fun u => W u * star (W (y-u))) y
    simp only [sub_self,sub_zero,sub_sub_cancel] at he
    conv_lhs => rw [← he]
    simp only [intervalIntegral.integral_of_le _hy.le]
    rw [
      Complex.star_def, ← integral_conj]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x _
    simp [Complex.star_def,mul_comm]
  have ht := congrArg Complex.im hs
  rw [Complex.star_def,Complex.conj_im] at ht
  linarith

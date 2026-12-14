import Mathlib.Analysis.Complex.Basic

theorem Conjectures.Goldbach.PortMarkedNestedCharacterErrorBudget : (by
  classical
  exact
    ∀ {ι : Type*} {characters : ι → Type*}
      (support : Finset ι) (indices : ∀ i, Finset (characters i))
      (coeff error : ι → ℝ) (column center : ∀ i, characters i → ℂ),
      (∀ i ∈ support, ∀ χ ∈ indices i, ‖column i χ - center i χ‖ ≤ error i) →
      ‖(∑ i ∈ support, (coeff i : ℂ) * ∑ χ ∈ indices i, column i χ) -
        (∑ i ∈ support, (coeff i : ℂ) * ∑ χ ∈ indices i, center i χ)‖ ≤
        ∑ i ∈ support, |coeff i| * ((indices i).card : ℝ) * error i) := by
  intro ι characters support indices coeff error column center h
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (fun χ hχ => h i hi χ hχ))

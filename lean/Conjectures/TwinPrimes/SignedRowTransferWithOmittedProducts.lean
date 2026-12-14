import Mathlib

theorem Conjectures.TwinPrimes.SignedRowTransferWithOmittedProducts : (by
  classical
  exact
    ∀ (n m : ℕ) (w : Fin n → ℝ) (x : Fin n → Fin m → ℝ)
        (K : Fin n → Finset (Fin m × Fin m)) (A : Finset (Fin n)),
      (∀ i, 0 < w i) →
      let V := ∑ i, w i * ∑ a ∈ K i, x i a.1 * x i a.2
      let D := ∑ i, w i * ∑ a ∈ (Finset.univ \ K i), |x i a.1 * x i a.2|
      0 ≤ V + D ∧ (∑ i ∈ A, ∑ j, x i j)^2 ≤ (∑ i ∈ A, (w i)⁻¹) * (V + D)) := by
  intro n m w x K A hw V D
  have key : ∀ i, (∑ j, x i j) ^ 2 ≤ ∑ a ∈ K i, x i a.1 * x i a.2 +
      ∑ a ∈ (Finset.univ \ K i), |x i a.1 * x i a.2| := by
    intro i
    have h1 : (∑ j, x i j) ^ 2 = ∑ a : Fin m × Fin m, x i a.1 * x i a.2 := by
      first
        | (rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]; done)
        | simp [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    have h2 : ∑ a : Fin m × Fin m, x i a.1 * x i a.2 = ∑ a ∈ K i, x i a.1 * x i a.2 +
        ∑ a ∈ (Finset.univ \ K i), x i a.1 * x i a.2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (K i))]
      ring
    have h3 : ∑ a ∈ (Finset.univ \ K i), x i a.1 * x i a.2 ≤
        ∑ a ∈ (Finset.univ \ K i), |x i a.1 * x i a.2| :=
      Finset.sum_le_sum (fun a _ => le_abs_self _)
    linarith [h1, h2, h3]
  have hVD : ∑ i, w i * (∑ j, x i j) ^ 2 ≤ V + D := by
    show ∑ i, w i * (∑ j, x i j) ^ 2 ≤ (∑ i, w i * ∑ a ∈ K i, x i a.1 * x i a.2) +
      ∑ i, w i * ∑ a ∈ (Finset.univ \ K i), |x i a.1 * x i a.2|
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i).le
    convert key i using 2
  have h0 : 0 ≤ ∑ i, w i * (∑ j, x i j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  have hT : ∑ i ∈ A, w i * (∑ j, x i j) ^ 2 ≤ ∑ i, w i * (∑ j, x i j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun i _ _ => mul_nonneg (hw i).le (sq_nonneg _))
  refine ⟨le_trans h0 hVD, ?_⟩
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    simp
  · have hG : 0 < ∑ i ∈ A, (w i)⁻¹ := Finset.sum_pos (fun i _ => inv_pos.mpr (hw i)) hA
    have hC : (∑ i ∈ A, ∑ j, x i j) ^ 2 / ∑ i ∈ A, (w i)⁻¹ ≤
        ∑ i ∈ A, (∑ j, x i j) ^ 2 / (w i)⁻¹ :=
      Finset.sq_sum_div_le_sum_sq_div A _ (fun i _ => inv_pos.mpr (hw i))
    have hE : ∑ i ∈ A, (∑ j, x i j) ^ 2 / (w i)⁻¹ = ∑ i ∈ A, w i * (∑ j, x i j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [div_inv_eq_mul, mul_comm]
    rw [div_le_iff₀ hG, hE] at hC
    calc (∑ i ∈ A, ∑ j, x i j) ^ 2 ≤ (∑ i ∈ A, w i * (∑ j, x i j) ^ 2) * ∑ i ∈ A, (w i)⁻¹ := hC
      _ ≤ (V + D) * ∑ i ∈ A, (w i)⁻¹ := mul_le_mul_of_nonneg_right (hT.trans hVD) hG.le
      _ = (∑ i ∈ A, (w i)⁻¹) * (V + D) := mul_comm _ _

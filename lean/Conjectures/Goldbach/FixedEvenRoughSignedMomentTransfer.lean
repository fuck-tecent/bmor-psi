import Mathlib

theorem Conjectures.Goldbach.FixedEvenRoughSignedMomentTransfer : (by
  classical
  exact ∀ (n : ℕ) (μ z y R D e : Fin n → ℝ) (C d f Δ : ℝ),
    (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 → 0 ≤ C →
    (∀ i, |z i| ≤ D i ∧ |y i| ≤ D i ∧ |z i - y i| ≤ R i ∧
      R i ≤ D i ∧ D i ≤ C + e i) → |d| + |f| ≤ Δ →
    let E := fun g : Fin n → ℝ => ∑ i, μ i * g i
    let N := fun g : Fin n → ℝ => Real.sqrt (E (fun i => (g i)^2))
    |(E (fun i => (z i)^2) - d) - (E (fun i => (y i)^2) - f)| ≤
      2 * C * E R + 2 * N e * N D + Δ) := by
  intro n μ z y R D e C d f Δ hμ _ _ h hΔ E N
  have hpt (i : Fin n) :
      |z i ^ 2 - y i ^ 2| ≤ 2 * C * R i + 2 * (|e i| * |D i|) := by
    obtain ⟨hz, hy, hd, hr, he⟩ := h i
    have hr0 := (abs_nonneg _).trans hd
    have hd0 := hr0.trans hr
    rw [sq_sub_sq, abs_mul, abs_of_nonneg hd0]
    calc
      _ ≤ (D i + D i) * R i :=
        mul_le_mul ((abs_add_le _ _).trans (add_le_add hz hy)) hd (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right (he.trans
          (add_le_add_right (le_abs_self (e i)) C)) hr0,
          mul_le_mul_of_nonneg_left hr (abs_nonneg (e i))]
  have hs : (∑ i, μ i * (|e i| * |D i|)) ≤ N e * N D := by
    have hh := Real.sum_sqrt_mul_sqrt_le Finset.univ
      (f := fun i => μ i * (e i)^2) (g := fun i => μ i * (D i)^2)
      (fun i => mul_nonneg (hμ i) (sq_nonneg _))
      (fun i => mul_nonneg (hμ i) (sq_nonneg _))
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hh
    rw [Real.sqrt_mul (hμ i), Real.sqrt_mul (hμ i), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq_eq_abs, mul_mul_mul_comm, Real.mul_self_sqrt (hμ i)]
  have hm : |E (fun i => z i ^ 2) - E (fun i => y i ^ 2)| ≤
      2 * C * E R + 2 * N e * N D := by
    dsimp only [E]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |μ i * z i ^ 2 - μ i * y i ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (2 * C * (μ i * R i) + 2 * (μ i * (|e i| * |D i|))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hμ i)]
        exact (mul_le_mul_of_nonneg_left (hpt i) (hμ i)).trans_eq (by ring)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hm ((abs_sub _ _).trans hΔ))

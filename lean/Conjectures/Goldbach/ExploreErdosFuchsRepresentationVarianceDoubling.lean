import Mathlib

theorem Conjectures.Goldbach.ExploreErdosFuchsRepresentationVarianceDoubling : (letI := Classical.propDecidable;
∀ (N : ℕ) (A : Finset ℕ), A.Nonempty → (∀ a ∈ A, a ≤ N) → let mu : ℝ := (Finset.sum A (fun a => (a : ℝ))) / (A.card : ℝ); Finset.sum A (fun a => Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2)) = 2 * (A.card : ℝ) * Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) ∧ Finset.sum A (fun a => Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2)) ≤ (1 / 2) * (A.card : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
  intro N A hA hN mu
  have hn0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  have hS : ∑ a ∈ A, (a : ℝ) = (A.card : ℝ) * mu := (mul_div_cancel₀ _ hn0).symm
  have hsum0 : ∑ a ∈ A, ((a : ℝ) - mu) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS]; ring
  have hexp : ∀ a b : ℝ, (a + b - 2 * mu) ^ 2 = (a - mu) ^ 2 + (b - mu) ^ 2 + 2 * ((a - mu) * (b - mu)) := by
    intro a b; ring
  have key : ∑ a ∈ A, ∑ b ∈ A, ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2 =
      2 * (A.card : ℝ) * ∑ a ∈ A, ((a : ℝ) - mu) ^ 2 := by
    have hT : ∀ a ∈ A, ∑ b ∈ A, ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2 =
        (A.card : ℝ) * ((a : ℝ) - mu) ^ 2 + ∑ b ∈ A, ((b : ℝ) - mu) ^ 2 := by
      intro a _
      rw [Finset.sum_congr rfl (fun (b : ℕ) _ => hexp (a : ℝ) (b : ℝ)), Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
        hsum0]
      ring
    rw [Finset.sum_congr rfl hT, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    ring
  refine ⟨key, ?_⟩
  rw [key]
  have e1 : ∑ a ∈ A, ((a : ℝ) - mu) ^ 2 = ∑ a ∈ A, ((a : ℝ) * ((a : ℝ) - mu)) - mu * ∑ a ∈ A, ((a : ℝ) - mu) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [hsum0, mul_zero, sub_zero] at e1
  have e2 : ∑ a ∈ A, ((a : ℝ) * ((a : ℝ) - mu)) ≤ ∑ a ∈ A, ((a : ℝ) * ((N : ℝ) - mu)) := by
    apply Finset.sum_le_sum
    intro a ha
    have h1 : (a : ℝ) ≤ N := by exact_mod_cast hN a ha
    have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  rw [← Finset.sum_mul, hS] at e2
  have hc : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have h3 : ∑ a ∈ A, ((a : ℝ) - mu) ^ 2 ≤ (A.card : ℝ) * ((N : ℝ) ^ 2 / 4) := by
    rw [e1]
    nlinarith [sq_nonneg ((N : ℝ) - 2 * mu), mul_nonneg hc (sq_nonneg ((N : ℝ) - 2 * mu))]
  nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two hc)]

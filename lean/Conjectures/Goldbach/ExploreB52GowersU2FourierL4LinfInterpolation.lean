import Mathlib

theorem Conjectures.Goldbach.ExploreB52GowersU2FourierL4LinfInterpolation : (letI := Classical.propDecidable;
∀ {α : Type} (Ω : Finset α) (a : α → ℝ) (B delta : ℝ),
  0 ≤ B → (∀ ξ ∈ Ω, 0 ≤ a ξ ∧ a ξ ≤ B) →
  let L2 : ℝ := Ω.sum (fun ξ => (a ξ) ^ (2 : ℕ))
  let U4 : ℝ := Ω.sum (fun ξ => (a ξ) ^ (4 : ℕ))
  (U4 ≤ B ^ (2 : ℕ) * L2) ∧
  (0 < L2 → 0 < delta → delta * L2 ^ (2 : ℕ) ≤ U4 →
    delta * L2 ≤ B ^ (2 : ℕ) ∧ Real.sqrt (delta * L2) ≤ B)) := by
  classical
  intro α Ω a B δ hB ha L2 U4
  have hfour : U4 ≤ B ^ 2 * L2 := by
    dsimp [U4, L2]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h₀, h₁⟩ := ha i hi
    calc
      a i ^ 4 = a i ^ 2 * a i ^ 2 := by ring
      _ ≤ B ^ 2 * a i ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ 2) (sq_nonneg _)
  refine ⟨hfour, fun hL hδ hlow => ?_⟩
  have hprod : (δ * L2) * L2 ≤ B ^ 2 * L2 := by
    rw [mul_assoc, ← pow_two]
    exact hlow.trans hfour
  have hle := le_of_mul_le_mul_right hprod hL
  exact ⟨hle, by simpa [Real.sqrt_sq hB] using Real.sqrt_le_sqrt hle⟩

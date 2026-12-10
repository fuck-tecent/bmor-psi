import Mathlib

theorem Conjectures.Goldbach.DyadicReflectedConductorGroupCauchy : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], (∃ k : ℕ, 1≤k ∧ N=2^k) →
      ∀ (j : ℕ) (T : Finset (DirichletCharacter ℂ N)),
        (∀ χ ∈ T, χ.conductor = 2^j ∧ χ (-1) = -1) →
        ∀ (a b : ℕ → ℂ),
          let I := (Finset.Ico 1 N).filter Odd
          let A := fun χ : DirichletCharacter ℂ N => ∑ p ∈ I, a p * χ (p : ZMod N)
          let B := fun χ : DirichletCharacter ℂ N => ∑ q ∈ I, b q * star (χ (-(q : ZMod N)))
          ‖(∑ χ ∈ T, A χ * B χ)/(N.totient : ℂ)‖ ≤
            Real.sqrt (∑ χ ∈ T, ‖A χ‖^2) * Real.sqrt (∑ χ ∈ T, ‖B χ‖^2)/(N.totient : ℝ)) := by
  classical
  intro N _ _ j T _ a b
  let I := (Finset.Ico 1 N).filter Odd
  let A := fun χ : DirichletCharacter ℂ N => ∑ p ∈ I, a p * χ (p : ZMod N)
  let B := fun χ : DirichletCharacter ℂ N => ∑ q ∈ I, b q * star (χ (-(q : ZMod N)))
  change ‖(∑ χ ∈ T, A χ * B χ)/(N.totient:ℂ)‖ ≤
    Real.sqrt (∑ χ ∈ T, ‖A χ‖^2) * Real.sqrt (∑ χ ∈ T, ‖B χ‖^2)/(N.totient:ℝ)
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ χ ∈ T, ‖A χ * B χ‖ := norm_sum_le ..
    _ = ∑ χ ∈ T, ‖A χ‖ * ‖B χ‖ := Finset.sum_congr rfl fun _ _ => norm_mul ..
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt T _ _

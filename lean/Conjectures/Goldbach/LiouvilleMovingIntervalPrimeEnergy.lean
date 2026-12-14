import Mathlib
import Main
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Conjectures.Goldbach.LiouvilleMovingIntervalPrimeEnergy.Transfer

theorem Conjectures.Goldbach.LiouvilleMovingIntervalPrimeEnergy : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ a : ℕ → ℂ, (∀ p : ℕ, Nat.Prime p → ‖a p‖ ≤ 1) →
      ∀ l h : ℕ → ℕ,
      let S := fun n : ℕ =>
        ∑ p ∈ (Finset.Ioc (X/2) X).filter (fun p => Nat.Prime p ∧
            l n < p ∧ p ≤ h n ∧ p < n ∧ n-p ≤ X),
          a p * (-1 : ℂ)^(n-p).primeFactorsList.length
      Real.log (X : ℝ)^2 * (∑ n ∈ Finset.Icc 1 (2*X), ‖S n‖^2) ≤ ε * (X : ℝ)^3) := by
  obtain ⟨C,x₀,hc,_,h⟩ :=
    Conjectures.NegMoments.ExpsumUniformGrhClosure LFunction_eq_zero_re
  exact MovingPrime.transfer C x₀ hc (fun x α hx => (h x α hx).2)



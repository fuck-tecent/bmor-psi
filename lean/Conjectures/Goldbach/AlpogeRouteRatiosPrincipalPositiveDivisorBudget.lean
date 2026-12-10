import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalPositiveDivisorBudget.Euler
import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalPositiveDivisorBudget.Estimates

theorem Conjectures.Goldbach.AlpogeRouteRatiosPrincipalPositiveDivisorBudget : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if Nat.Prime p ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let a := fun d : ℕ =>
      if Odd d ∧ Squarefree d then
        ∏ p ∈ d.primeFactors, (1 : ℝ)/((p : ℝ)-2)
      else 0
    Summable (fun d : ℕ => a d/(d : ℝ)) ∧
      C₀*(∑' d : ℕ, a d/(d : ℝ)) = 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        (∑ d ∈ Finset.Icc 1 N, a d) ≤ 3*(1+Real.log (N : ℝ)) ∧
        (∑' d : ℕ, if N < d then a d/(d : ℝ) else 0) ≤ 6/(N : ℝ)) := by
  exact ⟨PositiveDivisors.euler.1,PositiveDivisors.euler.2,PositiveDivisors.estimates⟩


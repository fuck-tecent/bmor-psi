import Mathlib
import Conjectures.Goldbach.BandDivisorMomentsThroughTwelve.BandLimits

theorem Conjectures.Goldbach.BandDivisorMomentsThroughTwelve : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →

    let X := N/4
    let P := (Finset.Ioc X (2*X)).filter Nat.Prime
    let R := fun p : ℕ => (N-p).primeFactors.filter fun r =>
      ¬ r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N
    let μ := Real.log (7/4)

    ∀ j : ℕ, j ≤ 12 →
      |(∑ p ∈ P, Real.log p * (((R p).card.choose j : ℕ) : ℝ)) -
         X * μ^j / (j.factorial : ℝ)| ≤ ε * X) := by
  intro ε he
  obtain ⟨N₀,h⟩ := Filter.eventually_atTop.1 (BandMoments.moments ε he)
  exact ⟨N₀,fun N hN _ => h N hN⟩

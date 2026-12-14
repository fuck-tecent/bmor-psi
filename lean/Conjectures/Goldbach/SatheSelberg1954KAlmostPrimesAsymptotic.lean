import Mathlib
import Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic

theorem Conjectures.Goldbach.SatheSelberg1954KAlmostPrimesAsymptotic : (letI := Classical.propDecidable;
∀ k : ℕ, k ≥ 1 → ∀ ε : ℝ, ε > 0 → ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
  |((((Finset.Icc 1 X).filter (fun n : ℕ => n.primeFactors.card = k)).card : ℝ) /
      (((X : ℝ) / Real.log (X : ℝ)) *
        ((Real.log (Real.log (X : ℝ))) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)))) - 1| ≤ ε) := by
  intro k hk ε hε
  have lim := Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic k hk
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp lim ε hε)
  refine ⟨max 3 N,le_max_left _ _,fun X hX => ?_⟩
  have h := hN X ((le_max_right 3 N).trans hX)
  simpa only [Real.dist_eq] using h.le

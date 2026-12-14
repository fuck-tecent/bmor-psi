import Mathlib
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointCutObservation
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofOddArithmeticFromToralOrbits
theorem Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla : (letI := Classical.propDecidable;
∀ (k : ℕ) (h : Fin (2 * k + 1) → ℕ),
  Function.Injective h →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((∏ j : Fin (2 * k + 1),
              ((-1 : ℝ) ^ (Nat.primeFactorsList (n + h j)).length)) /
           (n : ℝ))| ≤
          ε * Real.log x) := by
  exact OddLogChowla.odd_log_chowla_of_toral_orbits (fun _ h _ =>
    OddLogChowla.finite_toral_orbit_cancellation (fun i => (h i : ℤ)))

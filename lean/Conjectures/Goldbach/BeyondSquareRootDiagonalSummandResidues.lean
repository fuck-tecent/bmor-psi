import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Energy
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowReduction

theorem Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues : (by
  classical
  exact
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let G : ℕ → ℝ := fun n =>
      ∑ p ∈ Finset.range (n + 1), w p * w (n - p)
    let D : ℕ → ℕ → ℝ := fun r n =>
      ∑ p ∈ (Finset.range (n + 1)).filter
        (fun p => p ≠ n - p ∧ p % r = (n - p) % r), w p * w (n - p)
    let P : ℕ → Finset ℕ := fun m =>
      (Finset.Ioc (m ^ (3 : ℕ)) (2 * m ^ (3 : ℕ))).filter Nat.Prime
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      let X := m ^ (5 : ℕ)
      (∑ r ∈ P m, ∑ n ∈ (Finset.Ioc X (2 * X)).filter
        (fun n => Even n ∧ ¬ r ∣ n), ((r : ℝ) * D r n - G n) ^ 2) ≤
        ε * ((P m).card : ℝ) * (X : ℝ) ^ 3) := by
  exact GBDiag.of_energy_small GBDiag.average_energy

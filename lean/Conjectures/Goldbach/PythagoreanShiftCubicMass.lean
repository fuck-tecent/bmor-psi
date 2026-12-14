import Conjectures.Goldbach.PythagoreanShiftCubicMass.Pointwise
import Conjectures.Goldbach.PythagoreanShiftCubicMass.Average
import Conjectures.Goldbach.PythagoreanShiftCubicMass.Finish

theorem Conjectures.Goldbach.PythagoreanShiftCubicMass : (by
  classical
  exact
    let shifts : ℕ → Finset ℕ := fun N =>
      (Finset.Icc 1 ⌊(Real.log (N : ℝ)) ^ (5 / 2 : ℝ)⌋₊).filter (fun k => 30 ∣ k)
    let mid : ℕ → ℕ → Finset ℕ := fun N k =>
      (Finset.range N).filter (fun a : ℕ =>
        N ≤ 3 * a ∧ 3 * a ≤ 2 * N ∧
        32 * k ^ 2 + 2 ≤ a ∧ a + 18 * k ^ 2 + 2 ≤ N ∧
        (a - 32 * k ^ 2).Prime ∧ (N - a - 18 * k ^ 2).Prime)
    let left : ℕ → ℕ → Finset ℕ := fun N k => (mid N k).filter Nat.Prime
    let right : ℕ → ℕ → Finset ℕ := fun N k =>
      (mid N k).filter (fun a : ℕ => (N - a).Prime)
    let B := fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ 3
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (∑ k ∈ shifts N, (((left N k).card : ℝ) + ((right N k).card : ℝ)) ^ 3) ≤
        C * ((shifts N).card : ℝ) * (B N) ^ 3) := by
  exact ShiftCube.finish ShiftCube.pointwise (ShiftCube.average ShiftCube.eventually_cutoff)

import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationGridMeanSquare.GridMeanSquare

theorem Conjectures.Goldbach.KcDeviationGridMeanSquare : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), 3 ≤ N → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ N → ∀ (ξ : ℝ), 0 < ξ → ξ ≤ 2 → let L := Real.log (3 * N); let w := fun u : ℝ => ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)); let F := fun x : ℝ => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)); let s := fun (b : ℕ) (u : ℝ) => (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))) / ((Nat.totient q : ℂ) * w u); (∫ u in (-ξ)..ξ, ∑ b ∈ Finset.range q, ‖F ((b : ℝ) / (q : ℝ) + u) - s b u‖ ^ 2) ≤ C * (q : ℝ) * N * ξ * L ^ 2) := by
  exact KcDeviation.kc_deviation_grid_mean_square_under_grh
    (fun d _ ψ _ s h0 h1 hz => LFunction_eq_zero_re d ψ s h0 h1 hz)

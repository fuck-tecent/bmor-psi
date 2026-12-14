import Mathlib
import Conjectures.Goldbach.Halasz1968ComplexMultiplicativeMeanValueZero

theorem Conjectures.Goldbach.Halasz1968MultiplicativeMeanValueZero : (letI := Classical.propDecidable;
∀ f : ℕ → ℂ, f 1 = 1 →
  (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
  (∀ n : ℕ, ‖f n‖ ≤ 1) →
  (∀ t : ℝ, ∀ B : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X ≥ X₀ →
    (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
      (1 - (f p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)) ≥ B) →
  ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, N₀ ≥ 1 ∧ ∀ N : ℕ, N ≥ N₀ →
    ‖(∑ n ∈ Finset.Icc 1 N, f n) / (N : ℂ)‖ ≤ ε) := by
  intro f hOne hMul hNorm hDist ε hε
  have lim := Conjectures.Goldbach.Halasz1968ComplexMultiplicativeMeanValueZero f hOne hMul
    (fun n _ => hNorm n) (fun t M => by
      obtain ⟨P,hP⟩ := hDist t M
      exact ⟨P,hP P le_rfl⟩)
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp lim ε hε)
  refine ⟨max 1 N₀,le_max_left _ _,fun N hN => ?_⟩
  simpa only [dist_zero_right] using (hN₀ N ((le_max_right 1 N₀).trans hN)).le

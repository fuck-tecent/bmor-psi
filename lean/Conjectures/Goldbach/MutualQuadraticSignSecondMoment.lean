import Conjectures.Goldbach.MutualQuadraticSignSecondMoment.Assembly
import Conjectures.Goldbach.MutualQuadraticSignSecondMoment.TypeII

theorem Conjectures.Goldbach.MutualQuadraticSignSecondMoment : (by
  classical
  exact
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let χ : ℕ → ℕ → ℝ := fun p q =>
      if q ∣ p then 0 else
        if ∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q then 1 else -1
    let Q : ℕ → ℝ := fun N =>
      ∑ p ∈ Finset.range (N + 1),
        w p * w (N - p) * χ p (N - p)
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        (∑ N ∈ (Finset.Ioc X (2 * X)).filter
          (fun N => 4 ∣ N ∧ ¬ ∃ k : ℕ, k ^ (2 : ℕ) = N), (Q N) ^ 2) ≤
          C * Real.rpow (X : ℝ) (3 - δ)) :=
  QuadSign.frozen_of_typeII (by
    obtain ⟨C, δ, hC, hδ, hδ1, X₀, hX₀, h⟩ := QuadSignTypeII.typeII_energy_bound
    exact ⟨C, δ, hC, hδ, hδ1, X₀, hX₀, fun X R hX hXR hRX P hP hp χ hn hnorm =>
      h X R hX hXR hRX P hP hp χ hn hnorm⟩)

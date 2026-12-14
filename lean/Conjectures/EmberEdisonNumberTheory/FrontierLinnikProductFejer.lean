import Conjectures.EmberEdisonNumberTheory.FrontierRowEnergy
import Conjectures.EmberEdisonNumberTheory.FrontierLinnikProductFejer.Goldbach.Linnik4WindowsAuxProduct

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierLinnikProductFejer :
    (∀ (B : Set (ℝ × ℝ)), MeasurableSet B →
      (∀ z t : ℝ, (t + 1, z) ∈ B ↔ (t, z) ∈ B) →
      (∀ z t : ℝ, (z, t + 1) ∈ B ↔ (z, t) ∈ B) →
      ∀ i j : ℕ,
      let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ico 0 1)
      let ν : MeasureTheory.Measure (ℝ × ℝ) := μ.prod μ
      let band := fun m : ℕ => Finset.Ioo (-((2 : ℤ)^m)) ((2 : ℤ)^m)
      ∃ (ψ : ℝ × ℝ → ℝ) (c : ℤ → ℤ → ℂ),
        Continuous ψ ∧
        (∀ y, 0 ≤ ψ y ∧ ψ y ≤ (Real.pi^2/4)^2) ∧
        (∀ y, (ψ y : ℂ) = ∑ k ∈ band i, ∑ l ∈ band j,
          c k l * Complex.exp (2 * Real.pi * ((((k : ℝ)*y.1 + (l : ℝ)*y.2 : ℝ) : ℂ)) * Complex.I)) ∧
        (c 0 0).re = (Real.pi^2/4)^2 * ν.real B ∧
        (MeasureTheory.integral ν (fun y => ψ y ^ 2)) =
          ∑ p ∈ band i ×ˢ band j, ‖c p.1 p.2‖ ^ 2 ∧
        (∀ C : ℝ, 0 ≤ C → ν.real B ≤ C * (2 : ℝ)^(-(67/200 : ℝ) * (i+j : ℕ)) →
          (∑ k ∈ band i, ∑ l ∈ band j, ‖c k l‖) ≤
            2 * Real.sqrt (((Real.pi^2/4)^2)^2 * C) *
              (2 : ℝ)^((1-(67/200 : ℝ)) * (i+j : ℕ)/2)) ∧
        (∀ y, (∀ t : ℝ × ℝ,
          t.1 ∈ Set.Ico (-(1 / (2 * (2 : ℝ)^i))) (1 / (2 * (2 : ℝ)^i)) →
          t.2 ∈ Set.Ico (-(1 / (2 * (2 : ℝ)^j))) (1 / (2 * (2 : ℝ)^j)) →
          y - t ∈ B) → 1 ≤ ψ y)) := by
  intro B hB h₁ h₂ i j
  let h : Goldbach.Linnik4.Win.TSet B := ⟨hB, h₁, h₂⟩
  refine ⟨Goldbach.Linnik4.Win.smooth B i j, Goldbach.Linnik4.Win.smoothCoeff B i j,
    Goldbach.Linnik4.Win.continuous_smooth h i j, Goldbach.Linnik4.Win.smooth_bounds h i j,
    ?_, Goldbach.Linnik4.Win.smoothCoeff_zero h i j, Goldbach.Linnik4.Win.smooth_parseval h i j,
    ?_, ?_⟩
  · intro y
    simpa only [Goldbach.e, Complex.ofReal_mul, Complex.ofReal_ofNat, Goldbach.Linnik.band] using
      Goldbach.Linnik4.Win.smooth_fourier h i j y
  · intro C hC hdev
    exact Goldbach.Linnik4.Win.smooth_wiener_le h C hC i j hdev
  · intro y hy
    apply Goldbach.Linnik4.Win.smooth_ge_one_of_central h i j y
    intro t ht₁ ht₂
    apply hy t
    · simpa [Goldbach.Linnik.Windows.centralInterval] using ht₁
    · simpa [Goldbach.Linnik.Windows.centralInterval] using ht₂

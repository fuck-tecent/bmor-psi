import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisFourTermPowerFiniteness.FourTerm

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/four_term/FourTerm.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisFourTermPowerFiniteness : (by
  exact
    let H := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), 7 ≤ N → N ≠ 8 →
      ∀ c x : Fin 4 → K, (∀ i, c i ≠ 0) → (∑ i, c i * x i ^ N = 0) →
        (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) →
      (N : ℝ) * Height.logHeight x ≤ Height.logHeight c⁻¹ +
        (ack 13 28 : ℝ) * (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
          (_ : ∃ i, v.valuation K (c i) ≠ 1), Real.log (Ideal.absNorm v.asIdeal)) +
        (ack 13 (Module.finrank ℚ K + 29) : ℝ) * (1 + Real.log |(NumberField.discr K : ℝ)|)
    H → ∀ (N : ℕ) (c : Fin 4 → ℤ), (∀ i, c i = 1 ∨ c i = -1) →
      ((ack 13 30 : ℝ) < N * Real.log 2 →
        ¬ ∃ x : Fin 4 → ℤ, (∑ i, c i * x i ^ N = 0) ∧
          ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) ∧
      (7 ≤ N → N ≠ 8 → {x : Fin 4 → ℤ | Finset.univ.gcd x = 1 ∧
        (∑ i, c i * x i ^ N = 0) ∧
        ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0}.Finite)) := by
  dsimp only
  intro h N c hc
  have hBound : FourTermEquation.Statement := by
    intro K _ _ n hn hn8 f x hf hx hp
    unfold FourTermEquation.Arithmetic.PlaneOctic.HeightLe
      FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count
    have h' := h K n hn hn8 f x hf hx hp
    convert h' using 1 <;> ring
  exact ⟨fun hN ⟨x, hx, hp⟩ => FourTermFromAlpoge.no_solution_large hBound hN c hc x hx hp,
    fun hn hn8 => FourTermFromAlpoge.primitive_solutions_finite hBound hn hn8 c hc⟩

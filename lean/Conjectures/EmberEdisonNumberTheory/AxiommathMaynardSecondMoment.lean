import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.Sieve.S2m.SecondMoment

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment :
    (∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ H : Finset ℕ, (∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ H, ¬ Nat.ModEq p h a) → H.card = k →
    ∀ (θ δ : ℝ), θ ∈ Set.Ioo 0 1 → 0 < δ → δ < θ / 2 →
    ∀ F : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F →
    Function.support F ⊆ {t : EuclideanSpace ℝ (Fin k) | (∀ i, 0 ≤ t i) ∧ Finset.univ.sum (fun i => t i) ≤ 1} →
    let Fmax := sSup ((fun t : EuclideanSpace ℝ (Fin k) =>
      |F t| + Finset.univ.sum (fun i => |fderiv ℝ F t (EuclideanSpace.single i 1)|)) ''
      {t : EuclideanSpace ℝ (Fin k) | ∀ i, t i ∈ Set.Icc (0 : ℝ) 1})
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
    let R : ℝ := (N : ℝ) ^ (θ / 2 - δ)
    let D₀ := Real.log (Real.log (Real.log (N : ℝ)))
    let W := primorial ⌊D₀⌋₊
    ∀ l : (Fin k → ℕ) →₀ ℝ, l.HasPermissibleSupport ⌊R⌋₊ W →
    (∀ d, |(PrimeGaps.lToY l) d| ≤ Fmax) →
    ∀ m : Fin k,
      |(∑' r : Fin k → ℕ, if r m = 1 ∧ (∀ i, i ≠ m → 1 ≤ r i ∧ (r i).Coprime W) then
          (PrimeGaps.ym m l r) ^ 2 / ((Finset.univ.erase m).prod (fun i => (ArithmeticFunction.detotient (r i) : ℝ)))
        else 0) -
        (∑' r : Fin k → ℕ, if r m = 1 ∧ (∀ i, i ≠ m → 1 ≤ r i ∧ (r i).Coprime W) then
          (∑' a : ℕ, (PrimeGaps.lToY l) (Function.update r m a) / (a.totient : ℝ)) ^ 2 /
            ((Finset.univ.erase m).prod (fun i => (ArithmeticFunction.detotient (r i) : ℝ)))
        else 0)| ≤ C * Fmax ^ 2 * (W.totient : ℝ) ^ (k + 1) * (Real.log R) ^ (k + 1) /
          ((W : ℝ) ^ (k + 1) * D₀)) := by
  intro k hk
  obtain ⟨C, hC, h⟩ := PrimeGaps.lem_S2m_second_moment hk
  refine ⟨C, hC, ?_⟩
  intro H hH hcard θ δ hθ hδ hδθ F hF hsupp
  obtain ⟨N₀, hN₀⟩ := h H hH hcard θ δ hθ hδ hδθ F hF hsupp
  refine ⟨N₀, ?_⟩
  intro N hN
  dsimp only
  intro l hl hy m
  have hbound : (PrimeGaps.lToY l).maxRealAbs ≤ MaynardSmoothY.Fmax F :=
    Finsupp.maxRealAbs_le_iff.mpr hy
  exact hN₀ N hN l hl hbound m

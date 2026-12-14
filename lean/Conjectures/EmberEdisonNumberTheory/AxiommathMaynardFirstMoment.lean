import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardFirstMoment.PrimeGapsTheory.Sieve.Common.SijD0_FirstMoment
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardWeight

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathMaynardFirstMoment :
    (by
      classical
      exact let restrictedCoprime : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin k → Fin k → ℕ) → Prop :=
          fun {k} u s => ∀ i j : Fin k, i ≠ j → Nat.gcd (s i j) (u i) = 1 ∧
            Nat.gcd (s i j) (u j) = 1 ∧
            (∀ a : Fin k, a ≠ j → a ≠ i → Nat.gcd (s i j) (s i a) = 1) ∧
            (∀ b : Fin k, b ≠ i → b ≠ j → Nat.gcd (s i j) (s b j) = 1)
        let boldA : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin k → Fin k → ℕ) → (Fin k → ℕ) :=
          fun {k} u s j => u j * ∏ i ∈ Finset.univ.erase j, s j i
        let boldB : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin k → Fin k → ℕ) → (Fin k → ℕ) :=
          fun {k} u s j => u j * ∏ i ∈ Finset.univ.erase j, s i j
        ∀ k : ℕ, 2 ≤ k →
            ∀ (θ δ : ℝ), θ ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) (θ / 2) →
            ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
            let R : ℝ := (N : ℝ) ^ (θ / 2 - δ)
            let D₀ := Real.log (Real.log (Real.log (N : ℝ)))
            let W := primorial ⌊D₀⌋₊
            ∀ lam : (Fin k → ℕ) →₀ ℝ, lam.HasPermissibleSupport ⌊R⌋₊ W →
              ((N : ℝ) / (W : ℝ)) *
                |∑' u : Fin k → ℕ, ∑' s : Fin k → Fin k → ℕ,
                  (if ((∀ i, 1 ≤ u i) ∧ (∀ i, s i i = 1) ∧ (∀ i j, i ≠ j → 1 ≤ s i j) ∧
                        restrictedCoprime u s ∧
                        (∃ i j : Fin k, i ≠ j ∧ ⌊D₀⌋₊ < s i j)) then
                    (∏ i, (ArithmeticFunction.moebius (u i) : ℝ) ^ 2 / (Nat.totient (u i) : ℝ)) *
                    (∏ p ∈ (Finset.univ.offDiag : Finset (Fin k × Fin k)),
                        (ArithmeticFunction.moebius (s p.1 p.2) : ℝ) /
                          (Nat.totient (s p.1 p.2) : ℝ) ^ 2) *
                    PrimeGaps.lToY lam (boldA u s) * PrimeGaps.lToY lam (boldB u s)
                  else 0)| ≤
                C * (Finsupp.maxRealAbs (PrimeGaps.lToY lam)) ^ 2 * (Nat.totient W : ℝ) ^ k *
                  (N : ℝ) * (Real.log R) ^ k / ((W : ℝ) ^ (k + 1) * D₀)) := by
  dsimp only
  intro k hk θ δ hθ hδ
  obtain ⟨C, hC, N₀, h⟩ := PrimeGaps.lem_S1_sij_D0 (k := k) hk θ δ hθ hδ
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN
  intro lam hlam
  exact h N hN lam hlam

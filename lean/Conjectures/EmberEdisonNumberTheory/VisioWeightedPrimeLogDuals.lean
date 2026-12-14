import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioWeightedPrimeLogDuals.PrimeLogDuals

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Visio-Vanitas.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/WeightedSieveDualsAndRoughChowla.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioWeightedPrimeLogDuals : (by
  classical
  exact
    let m₁ := fun t : List ℝ =>
      (Finset.univ.filter fun i : Fin t.length => t[i] ≤ (1 / 2 : ℝ)).card
    let m₂ := fun t : List ℝ =>
      (Finset.univ.filter fun p : Fin t.length × Fin t.length =>
        p.1 < p.2 ∧ t[p.1] + t[p.2] < (3 / 5 : ℝ)).card
    (∀ (ι : Type) (s : Finset ι) (w : ι → ℝ) (t : ι → List ℝ),
      (∀ x ∈ s, 0 ≤ w x) → (∀ x ∈ s, ∀ y ∈ t x, (1 / 5 : ℝ) < y) →
      (∀ x ∈ s, (t x).sum = 1) →
      let M := ∑ x ∈ s, w x
      let S₁ := ∑ x ∈ s, (m₁ (t x) : ℝ) * w x
      let S₂ := ∑ x ∈ s, (m₂ (t x) : ℝ) * w x
      let L := ∑ x ∈ s, (-1 : ℝ) ^ (t x).length * w x
      let P₁ := ∑ x ∈ s, if (t x).length = 1 then w x else 0
      3 * M - 2 * S₁ - L ≤ 4 * P₁ ∧ 5 * M - 4 * S₁ + 2 * S₂ - L ≤ 6 * P₁) ∧
    (∀ a b : ℝ, (1 / 5 : ℝ) < a → (1 / 5 : ℝ) < b → a + b = 1 → a < 1 / 2 →
      5 - 4 * (m₁ [a,b] : ℝ) + 2 * (m₂ [a,b] : ℝ) - (-1 : ℝ) ^ [a,b].length = 0) ∧
    (∀ t : List ℝ, (∀ y ∈ t, (1 / 5 : ℝ) < y) → t.sum = 1 → t.length = 4 →
      5 - 4 * (m₁ t : ℝ) + 2 * (m₂ t : ℝ) - (-1 : ℝ) ^ t.length = 0)) := by
  classical
  dsimp only
  refine ⟨?_, SieveParity.WeightedSieveDualsAndRoughChowla.weighted_sieve_6P1_zero_slack_cases⟩
  intro ι s w t hw hg hs
  exact ⟨SieveParity.WeightedSieveDualsAndRoughChowla.weighted_sieve_4P1_inequality s w t hw hg hs,
    SieveParity.WeightedSieveDualsAndRoughChowla.weighted_sieve_6P1_sharp_dual s w t hw hg hs⟩

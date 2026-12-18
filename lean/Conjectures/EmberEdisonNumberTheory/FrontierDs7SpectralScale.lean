import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface
import Conjectures.EmberEdisonNumberTheory.FrontierDs7SpectralScaleExplicit

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs7SpectralScale :
  (∀ (ω : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) ω → Function.support ω ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) → ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ), 0 < R → 0 < m → 1 ≤ H → 1 / 2 ≤ J → (s = 1 ∨ s = -1) → ‖Goldbach.DS7.classicalModulusAverage R m H J s γ ω τ‖ ≤ K * Goldbach.DS7.publishedScaleFactor R m H J ε * ((1 + |τ|) ^ (7 : ℕ) * Real.sqrt (∑ j ∈ Goldbach.DS7.determinantDyad J, ‖γ j‖ ^ 2))) ∧ (∀ (R m : ℕ) (H J F U ε : ℝ), 0 < R → 0 < H → 0 < F → 0 ≤ J → 1 ≤ U → F ^ 2 ≤ (R : ℝ) → F ^ 2 ≤ H → J / (R : ℝ) ≤ U → (m : ℝ) / H ^ 2 ≤ U → Goldbach.DS7.publishedScaleFactor R m H J ε ≤ 8 * (((R : ℝ) * m * J * (H * Real.sqrt (R : ℝ))) ^ ε) * (H * Real.sqrt (R : ℝ)) * U ^ 2 * (H / F ^ 2) ^ (1 / 2 : ℝ) * ((R.gcd m : ℝ)) ^ (1 / 4 : ℝ)) ∧ (∀ (M : Type*) [AddCommMonoid M] (K : ℕ) (F : ℕ → M), (∑ j ∈ Finset.Icc 1 K, F j) = ∑ k ∈ Finset.range (K.log2 + 2), ∑ j ∈ Goldbach.DS7.determinantDyad (Goldbach.DS7.determinantScale k), if j ≤ K then F j else 0) :=
  Conjectures.EmberEdisonNumberTheory.FrontierDs7SpectralScaleExplicit

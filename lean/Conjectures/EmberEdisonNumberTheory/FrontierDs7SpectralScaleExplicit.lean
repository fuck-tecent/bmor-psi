import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface
import Conjectures.EmberEdisonNumberTheory.FrontierDs7SpectralScaleExplicit.Goldbach.DoubleSieve7SpectralEstimateDyads
import Conjectures.EmberEdisonNumberTheory.FrontierDs7SpectralScaleExplicit.Goldbach.DoubleSieve7SpectralEstimateFactors

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7SpectralEstimateFactors (local checkout, sha256 48abde4497954f0889b0a896911506bc8713a72de157605b38a60a18acb1a026)
Source Goldbach.DoubleSieve7SpectralEstimateDyads (local checkout, sha256 aee91c55c013f7427dc3cada9819e09177cd3b388d0eaa3c105cafd011451ff6).
Adapted for Goldbach Proofs.
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs7SpectralScaleExplicit :
  (let publishedScaleFactor (R m : ℕ) (H J ε : ℝ) : ℝ :=
    let C := H * Real.sqrt (R : ℝ)
    let g := (R.gcd m : ℝ)
    let M := (m : ℝ) * J
    let T := C / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / g)) * Real.sqrt (max J (R : ℝ)))
    ((R : ℝ) * m * J * C) ^ ε * (1 + T) ^ (1 / 2 : ℝ) * (C ^ 2 / (C + Real.sqrt M)) *
      Real.sqrt (1 + M / C ^ 2 + Real.sqrt (g * m) / (R : ℝ)) *
      Real.sqrt (1 + M / C ^ 2 + J / (R : ℝ))
  let determinantScale (k : ℕ) : ℝ := match k with
    | 0 => 1 / 2
    | n + 1 => (2 : ℝ) ^ n
  (∀ (ω : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) ω → Function.support ω ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) → ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ), 0 < R → 0 < m → 1 ≤ H → 1 / 2 ≤ J → (s = 1 ∨ s = -1) → ‖Goldbach.DS7.classicalModulusAverage R m H J s γ ω τ‖ ≤ K * publishedScaleFactor R m H J ε * ((1 + |τ|) ^ (7 : ℕ) * Real.sqrt (∑ j ∈ Goldbach.DS7.determinantDyad J, ‖γ j‖ ^ 2))) ∧ (∀ (R m : ℕ) (H J F U ε : ℝ), 0 < R → 0 < H → 0 < F → 0 ≤ J → 1 ≤ U → F ^ 2 ≤ (R : ℝ) → F ^ 2 ≤ H → J / (R : ℝ) ≤ U → (m : ℝ) / H ^ 2 ≤ U → publishedScaleFactor R m H J ε ≤ 8 * (((R : ℝ) * m * J * (H * Real.sqrt (R : ℝ))) ^ ε) * (H * Real.sqrt (R : ℝ)) * U ^ 2 * (H / F ^ 2) ^ (1 / 2 : ℝ) * ((R.gcd m : ℝ)) ^ (1 / 4 : ℝ)) ∧ (∀ (M : Type*) [AddCommMonoid M] (K : ℕ) (F : ℕ → M), (∑ j ∈ Finset.Icc 1 K, F j) = ∑ k ∈ Finset.range (K.log2 + 2), ∑ j ∈ Goldbach.DS7.determinantDyad (determinantScale k), if j ≤ K then F j else 0)) := by
  refine ⟨fun ω hω hsω ε hε =>
      Goldbach.DS7.published_classical_bound Goldbach.DS7.publishedKloostermanBound_proved
        ω hω hsω ε hε,
    fun R m H J F U ε hR hH hF hJ hU hFR hFH hJU hmU =>
      Goldbach.DS7.publishedScaleFactor_le hR hH hF hJ hU hFR hFH hJU hmU,
    fun M _ K F => Goldbach.DS7.sum_determinantScale_dyads K F⟩

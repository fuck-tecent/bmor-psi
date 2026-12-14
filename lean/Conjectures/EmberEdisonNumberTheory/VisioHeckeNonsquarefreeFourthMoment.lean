import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.VisioHeckeNonsquarefreeFourthMoment.Upstream

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/UniversalDivisorHeckeSquaring.lean#L289-L360
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioHeckeNonsquarefreeFourthMoment :
    (∀ {ι : Type} (I : Finset ι) (ω : ι → ℝ) (lam : ι → ℕ → ℂ) (G : Finset ℕ)
    {θ y q_star C_d C_b τ_g K : ℝ} {d b : ℕ},
  0 ≤ θ → 0 < y → 0 < q_star → 0 < d → 0 < b → q_star ^ 2 / y ≤ (d : ℝ) →
  (∀ f ∈ I, 0 ≤ ω f) →
  (∀ f ∈ I, ‖lam f (d * b)‖ ^ 2 ≤
    τ_g * ∑ g ∈ G, ‖lam f (d / g)‖ ^ 2 * ‖lam f (b / g)‖ ^ 2) →
  (∀ f ∈ I, ∀ g ∈ G, ‖lam f (d / g)‖ ≤ C_d * ((d / g : ℕ) : ℝ) ^ θ) →
  (∀ f ∈ I, ∀ g ∈ G, ‖lam f (b / g)‖ ≤ C_b * ((b / g : ℕ) : ℝ) ^ θ) →
  (∀ g ∈ G, ∑ f ∈ I, ω f * ‖lam f (d / g)‖ ^ 2 ≤ K) →
  ∑ f ∈ I, ω f * ‖lam f (d * b)‖ ^ 4 ≤
    τ_g ^ 2 * (G.card : ℝ) ^ 2 * C_d ^ 2 * C_b ^ 4 * y ^ (2 * θ) * K *
      ((d * b : ℝ) / q_star) ^ (4 * θ)) := by
  exact SieveParity.UniversalDivisorHeckeSquaring.general_nonsqfree_mobius_fourth_moment_case1

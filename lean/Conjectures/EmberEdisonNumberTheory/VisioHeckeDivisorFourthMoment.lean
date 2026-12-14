import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioHeckeDivisorFourthMoment.DivisorMoments

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Visio-Vanitas.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/UniversalDivisorHeckeSquaring.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioHeckeDivisorFourthMoment : (∀ (ι : Type) (I : Finset ι) (ω : ι → ℝ) (L : ι → ℕ → ℂ) (χ : ℕ → ℂ)
      (θ y q C B : ℝ) (a b D : ℕ),
      0 ≤ θ → 0 < y → 0 < q → 0 < b → 0 < D → a = b * D → q ^ 2 / (y * (a : ℝ)) ≤ D →
      (∀ f ∈ I, 0 ≤ ω f) →
      (∀ f ∈ I, ‖L f a‖ = ‖L f b‖ * ‖L f D‖) →
      (∀ e, ‖χ e‖ ≤ 1) →
      (∀ f ∈ I, L f a * L f D = ∑ e ∈ D.divisors, χ e * L f (b * (D / e) ^ 2)) →
      (∀ f ∈ I, ‖L f b‖ ≤ C * (b : ℝ) ^ θ) →
      (∀ e ∈ D.divisors, ∑ f ∈ I, ω f * ‖L f (b * (D / e) ^ 2)‖ ^ 2 ≤ B) →
      ∑ f ∈ I, ω f * ‖L f a‖ ^ 4 ≤
        C ^ 2 * (D.divisors.card : ℝ) ^ 2 * y ^ (2 * θ) * B * ((a : ℝ) / q) ^ (4 * θ)) := by
  intro ι I ω L χ θ y q C B a b D hθ hy hq hb hD ha hscale hw hm hχ hs hc hB
  exact SieveParity.UniversalDivisorHeckeSquaring.universal_hecke_fourth_moment_case2
    I ω L χ hθ hy hq hb hD ha hscale hw hm hχ hs hc hB

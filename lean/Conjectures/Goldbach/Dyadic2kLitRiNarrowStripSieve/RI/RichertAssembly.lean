import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.AsymptoticReduction
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowSwitchMass
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.ProfileIdentities
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.TwinLower

/-! Combine the three one-sided main terms for the Richert sieve. -/

open Filter Finset

namespace Dyadic2k.RI
noncomputable section

open Dyadic2k.P3star (twinConstant)

theorem normalizedTotientMass_coefficient
    (k : ℕ) (lower : ℕ → ℝ) (upper₁ upper₂ : ℕ → ℕ → ℝ) :
    normalizedTotientMass k (coefficient (cutoffLo k) (cutoffMid k) (cutoffHi k) lower upper₁ upper₂) =
      normalizedTotientMass k lower -
        1 / 2 * normalizedTotientMass k (switchCoeff (cutoffLo k) (cutoffMid k) upper₁) -
        1 / 2 * normalizedTotientMass k (switchCoeff (cutoffMid k) (cutoffHi k) upper₂) := by
  unfold normalizedTotientMass
  simp only [coefficient, sub_div, mul_div_assoc, sum_sub_distrib, ← mul_sum]
  ring

theorem frozen_of_richert_mass_bounds
    (lower : ℕ → ℕ → ℝ) (upper₁ : ℕ → ℕ → ℕ → ℝ) (J : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hmargin : (198 / 100 : ℝ) < 2 * twinConstant * normalizedRichertProfile - 2 * ε)
    (hsieves : SieveWeightsEventuallyReady lower upper₁ (fun k => narrowSelbergUpper (lowLevel k)) J)
    (hlower : ∀ᶠ k in atTop,
      4 * twinConstant * lowerRichertShape - ε ≤ normalizedTotientMass k (lower k))
    (hupper₁ : ∀ᶠ k in atTop,
      normalizedTotientMass k (switchCoeff (cutoffLo k) (cutoffMid k) (upper₁ k)) ≤
        4 * twinConstant * (∫ t in a..middle, firstSwitchShape t / t) + ε) :
    NarrowStripFrozen := by
  let μ := 2 * twinConstant * normalizedRichertProfile
  apply frozen_of_sieve_core
  apply sieve_core_of_normalized_lower lower upper₁ (fun k => narrowSelbergUpper (lowLevel k)) J
    (μ - 2 * ε) hmargin hsieves
  filter_upwards [hlower, hupper₁, narrowSwitch_normalized_eventually_le ε hε]
    with k hL hU hN
  have hintegral :
      (∫ t in middle..b, narrowSwitchProfile t / t) =
        4 * twinConstant * (∫ t in middle..b, (1 : ℝ) / (t * (low - t))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold narrowSwitchProfile
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  change normalizedTotientMass k (switchCoeff (cutoffMid k) (cutoffHi k)
    (narrowSelbergUpper (lowLevel k))) ≤ _ at hN
  rw [hintegral] at hN
  rw [normalizedTotientMass_coefficient]
  rw [show μ = 2 * twinConstant * normalizedRichertProfile by rfl, ← richertShape_identity]
  linarith only [hL, hU, hN]

end
end Dyadic2k.RI

import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.EtaCheckBounds
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Weighted
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApprox

/-!
Pass from the integer checks to rigorous bounds for the Dirichlet eta function.
The interval hypotheses keep the two checks on the same parameter domain.
-/

namespace CesOsc.EtaCheck

theorem upper_sound {n k b : ℕ} {u : ℝ} {F : ℕ → Fixed.Pair}
    (_hk : 512 ≤ k) (_hn : 1 ≤ n) (hn' : n ≤ 4096) (hu : 0 ≤ u) (_hu' : u ≤ 1601)
    (hub : 227 * u ≤ 100 * (b : ℝ))
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ‖(j : ℂ) ^ (-rho u) - Fixed.cv k (Fixed.S k) (F j)‖ ≤ (2 : ℝ)^290 / Fixed.S k)
    (h : upper n k b F = true) :
    ‖ZetaApprox.eta (rho u)‖ ≤ (2 : ℝ)^320 / Fixed.S k := by
  have he := ZetaApprox.error_pow (n := n) (b := b) (u := u) (by rwa [abs_of_nonneg hu])
  exact upperTest_sound (ZetaApprox.denom_pos n) hn' he (Weighted.total_error n k F u hF) h

theorem lower_sound {n k b : ℕ} {u : ℝ} {F : ℕ → Fixed.Pair}
    (hk : 512 ≤ k) (_hn : 1 ≤ n) (hn' : n ≤ 4096) (hu : 0 ≤ u) (_hu' : u ≤ 1601)
    (hub : 227 * u ≤ 100 * (b : ℝ))
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ‖(j : ℂ) ^ (-rho u) - Fixed.cv k (Fixed.S k) (F j)‖ ≤ (2 : ℝ)^290 / Fixed.S k)
    (h : lower n k b F = true) :
    1 / (2 : ℝ)^65 ≤ ‖ZetaApprox.eta (rho u)‖ := by
  have he := ZetaApprox.error_pow (n := n) (b := b) (u := u) (by rwa [abs_of_nonneg hu])
  exact lowerTest_sound (ZetaApprox.denom_pos n) hk hn' he (Weighted.total_error n k F u hF) h

end CesOsc.EtaCheck

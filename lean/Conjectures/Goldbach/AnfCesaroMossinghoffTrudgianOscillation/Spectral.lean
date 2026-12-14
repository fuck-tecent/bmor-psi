import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.SpectralSums
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZeroMass

/-!
Spectral consequences of the one-sided bounds for the Cesàro error.
For the positive sign it suffices to test the Fourier series at zero.
For the negative sign the bound applies to any finite sample of distinct
positive ordinates on the critical line, without any assumption of simplicity.
-/

namespace CesOsc

theorem Spectral.mult_zero_of_RH (hRH : RiemannHypothesis) : mult 0 = 0 :=
  Spectral.mult_zero (hasSum_zeroMass hRH) zeroMass_upper.le

theorem false_of_positive_one (hRH : RiemannHypothesis) (ha : Positive (A 1)) : False :=
  Spectral.contradiction_one (hasSum_zeroMass hRH) zeroMass_lower zeroMass_upper.le ha

theorem sum_gain_lt (hRH : RiemannHypothesis) (ha : Positive (A (-1)))
    (S : Finset ℝ) (hS : ∀ u ∈ S, 0 < u ∧ riemannZeta (rho u) = 0) (t : ℝ) :
    ∑ u ∈ S, gain u t < 0.043095713 := by
  refine lt_of_le_of_lt (Spectral.bound_neg (hasSum_zeroMass hRH) zeroMass_upper.le ha S hS t) ?_
  linarith only [zeroMass_bounds.2]

theorem sum_gain_le (hRH : RiemannHypothesis) (ha : Positive (A (-1)))
    (S : Finset ℝ) (hS : ∀ u ∈ S, 0 < u ∧ riemannZeta (rho u) = 0) (t : ℝ) :
    ∑ u ∈ S, gain u t ≤ 0.0431 :=
  le_trans (sum_gain_lt hRH ha S hS t).le (by norm_num)

end CesOsc

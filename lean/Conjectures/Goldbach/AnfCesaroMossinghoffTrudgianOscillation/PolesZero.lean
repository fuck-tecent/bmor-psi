import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.MellinDReal

/-! The central point is not a zero of the Riemann zeta function. -/
namespace CesOsc

theorem mult_zero : mult 0 = 0 := by
  by_contra h
  have hz : riemannZeta (rho 0) = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero h
  apply zeta_ne_zero_real (x := 1 / 2) (by norm_num) (by norm_num)
  simpa [rho] using hz

end CesOsc

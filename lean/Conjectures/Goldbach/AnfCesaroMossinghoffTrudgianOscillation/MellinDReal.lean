import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.MellinDCore
import Conjectures.NegMoments.EulerMaclaurinZetaDisk

/-!
# Real nonvanishing of zeta with its pole removed

We use the Euler integral for the fractional part from
`Conjectures.NegMoments.EulerMaclaurinZetaDisk`, adapted there from
`LeventFixedAGrhProgression`. On the real interval `(0,1]`, its sign gives
a positive lower bound for the pole-removed function.
-/

noncomputable section
open MeasureTheory Set Complex
open private Conjectures.NegMoments.zeta_pole_removed_eq_floor_integral
  from Conjectures.NegMoments.EulerMaclaurinZetaDisk

namespace CesOsc

namespace MellinDReal

theorem zeta_reg_nonzero {x : ℝ} (hx : 0 < x) : riemannZeta₁ (x : ℂ) ≠ 0 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · let f (t : ℝ) := (t - (⌊t⌋₊ : ℝ)) * t ^ (-(x + 1))
    have hnonneg : 0 ≤ ∫ t in Ioi (1 : ℝ), f t := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht0 := (zero_lt_one.trans (show 1 < t from ht)).le
      exact mul_nonneg (Nat.zero_le_self_sub_floor ht0) (Real.rpow_nonneg ht0 _)
    have hreal : (∫ t in Ioi (1 : ℝ),
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((x : ℂ) + 1))) =
        Complex.ofReal (∫ t in Ioi (1 : ℝ), f t) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      dsimp only [f]
      rw [ofReal_mul, ofReal_cpow (zero_lt_one.trans (show 1 < t from ht)).le, ofReal_neg, ofReal_add, ofReal_one]
    rw [Conjectures.NegMoments.zeta_pole_removed_eq_floor_integral _ (by simpa using hx), hreal]
    intro h
    have h' := congrArg Complex.re h
    simp [Complex.mul_re] at h'
    have hle := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx1) hx.le) hnonneg
    exact (sub_pos.mpr (hle.trans_lt hx)).ne' h'
  · have hz : 1 < (x : ℂ).re := hx1
    rw [MellinDCore.zeta_reg_eq (by intro h; simp [h] at hz)]
    exact mul_ne_zero (sub_ne_zero.mpr (by intro h; simp [h] at hz))
      (riemannZeta_ne_zero_of_one_lt_re hz)

end MellinDReal

theorem zeta_ne_zero_real {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  have h : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
  rw [riemannZeta_eq_inv_sub_mul h]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h)) (MellinDReal.zeta_reg_nonzero hx)

end CesOsc

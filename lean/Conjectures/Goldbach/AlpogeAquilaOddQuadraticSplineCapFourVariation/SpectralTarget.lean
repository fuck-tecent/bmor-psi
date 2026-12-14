import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectralOperator
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ProfileDerivative

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Fit

def localError (eta : ℝ) : ℝ := 1/500+20*eta^(3/4:ℝ)

def sqLine (f : ℝ → ℝ) : ℝ := ∫ x, f x^2

def spectralSize (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (sqLine (spectralValue s f) + localError (eps*s)*sqLine f)

def spectrumConstant : ℝ :=
  eps^(1/12:ℝ)*normalizer (3/4)*
    Real.sqrt (normalizer (4/3)*(359/1000)/2)*(2/(499/500:ℝ))^(1/4:ℝ)

def spectralNone : ℝ := spectrumConstant * (5:ℝ)^(-(17/12:ℝ))*spectralSize 5 B

def spectralOne : ℝ := spectrumConstant * (5:ℝ)^(-(17/12:ℝ))*
  ∫ x in Ioo (0:ℝ) 5, spectralSize 5 (stepDiff x B)/x

def spectralTwo : ℝ := spectrumConstant *
  ∫ s in Ioo (0:ℝ) 5, s^(-(17/12:ℝ))/s *
    ∫ x in Ioo (0:ℝ) s, spectralSize s (stepDiff x (stepDiff s B))/x

theorem spectrumConstant_pos : 0 < spectrumConstant := by
  unfold spectrumConstant eps
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (normalizer_pos (by norm_num))) (Real.sqrt_pos.mpr
      (div_pos (mul_pos (normalizer_pos (by norm_num)) (by norm_num)) (by norm_num))))
    (Real.rpow_pos_of_pos (by norm_num) _)

end Fit
end AquilaSpline

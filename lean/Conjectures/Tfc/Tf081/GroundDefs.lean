import Conjectures.Tfc.Tf082SmoothTests.Estimates

/- Variation of Tf082SmoothTests.GroundProfile with alpha = k * e^2. -/
open TfcTf000 TF082Q MeasureTheory
namespace TF081
noncomputable section

def tuple (k e t : ℝ) (u : X → ℝ) := let p := 2/(2-e); target 3 (k*e^2) p (p*(2+t*e)) u
abbrev params (k e t : ℝ) : Parameters := ⟨3,k*e^2,2/(2-e),2/(2-e)*(2+t*e)⟩
def ea (k e t : ℝ) := t/(1+t)+k*(2*e+t*e^2)/(3*(1+t))
def eb (k e t : ℝ) := 1/(1+t)+k*(-2*e+e^2)/(3*(1+t))
def quotient (k e t : ℝ) (f : X → ℝ) :=
    interact (k*e^2) f / ((∫ x : X, |f x|^(2-e))^(ea k e t)*(∫ x : X, |f x|^(2+t*e))^(eb k e t))

end
end TF081

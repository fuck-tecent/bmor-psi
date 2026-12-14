import Conjectures.Tfc.Tf081.PotBase

namespace TF081
open Real
noncomputable def pot (k e t Q m s x y : ℝ) :=
  2*(Q*exp (-(k*e^2)*s)*sec k e t x y-m)/(k*e^2)
end TF081

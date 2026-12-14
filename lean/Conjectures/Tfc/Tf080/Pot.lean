import Conjectures.Tfc.Tf080.PotBase

namespace TF080
open Real
noncomputable def pot (e t Q m s x y : ℝ) :=
  2*(Q*exp (-(e^2)*s)*sec e t x y-m)/e^2
end TF080

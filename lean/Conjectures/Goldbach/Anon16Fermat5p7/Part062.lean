import Conjectures.Goldbach.Anon16Fermat5p7.Part055
import Conjectures.Goldbach.Anon16Fermat5p7.Part061

namespace F57Half.Ideals
open Polynomial Fermat57.Descent

theorem d7SquareInput : SquareInput (X^7-C (-(5^9/4:ℚ))) :=
  Fermat57.DSeptic.square_input

theorem d7HalveAllIdeals (I : Ideal (Curve (X^7-C (-(5^9/4:ℚ))))) (hi : I ≠ ⊥) :
    HasHalf I :=
  halveAllIdeals (monic_X_pow_sub_C _ (by decide : 7 ≠ 0))
    (natDegree_X_pow_sub_C _) d7_irred d7SquareInput I hi

end F57Half.Ideals

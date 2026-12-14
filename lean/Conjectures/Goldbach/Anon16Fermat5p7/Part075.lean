import Conjectures.Goldbach.Anon16Fermat5p7.Part070
import Conjectures.Goldbach.Anon16Fermat5p7.Part074

namespace F57Half.Overlap

theorem limitProved : IntegralLimit := by
  intro I p hp hpI g _ he h
  exact LocalTwo.integral_limit I p hp hpI g he h

theorem noPointsD (x y : ℚ) : y^2 ≠ 4*x^7+5^9 := noD7 limitProved x y

end F57Half.Overlap

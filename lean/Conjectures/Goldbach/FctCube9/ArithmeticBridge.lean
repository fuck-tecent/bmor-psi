import Conjectures.Goldbach.FctCube9.Orientation
import Mathlib.RingTheory.Int.Basic

namespace FctCube9

theorem cube_as_mordell (x y z : ℤ)
    (hxy : x.natAbs.Coprime y.natAbs)
    (hxz : x.natAbs.Coprime z.natAbs)
    (hyz : y.natAbs.Coprime z.natAbs)
    (h : x^3+y^9=z^2) :
    IsCoprime x (y^3) ∧ IsCoprime x z ∧ IsCoprime (y^3) z ∧
    x^3+(y^3)^3=z^2 := by
  refine ⟨?_,Int.isCoprime_iff_nat_coprime.mpr hxz,?_,?_⟩
  · apply Int.isCoprime_iff_nat_coprime.mpr
    simpa [Int.natAbs_pow] using hxy.pow_right 3
  · apply Int.isCoprime_iff_nat_coprime.mpr
    simpa [Int.natAbs_pow] using hyz.pow_left 3
  · rwa [← pow_mul]

end FctCube9


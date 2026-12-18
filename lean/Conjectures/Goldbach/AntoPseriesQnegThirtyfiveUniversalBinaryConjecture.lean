import Mathlib
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Conclusion

theorem Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture : (by
  classical
  exact ∀ f : PowerSeries (QuadraticAlgebra ℤ (-9) 1),
    ∃ g h : PowerSeries (QuadraticAlgebra ℤ (-9) 1),
      Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  exact Disc35.powerSeriesBridge Disc35.allplane35

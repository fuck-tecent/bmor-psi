import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperOrderSharp
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperWeightFinal

namespace Conjectures.Goldbach.Ford

theorem divisorDiagonal_upper :
    ∃ b : ℝ, 0 < b ∧ ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      ((divisorInterval (4*y^2) y).card : ℝ) ≤ b * (y : ℝ)^2 / logWeight y :=
  divisorDiagonal_upper_of_squarefreeRect
    (squarefreeRectEstimate_of_sharpSupportMass (sharpSupportMass_of_envelope Order.sharpEnvelopeMoment))

end Conjectures.Goldbach.Ford

import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Correlations
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Boundary
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Signed

namespace Disc35
open Model

/-- The three hypotheses of `Signed.find_pair` share the same finite set
and positive scale. The reflected weights are evaluated at `z - x`. -/
theorem three_estimates {z : R} (hz : z ≠ 0) :
    ∃ (X : ℕ) (s : Finset R) (Z : ℝ),
      let a := data_of_element X
      let b := fun x => a (z - x)
      0 < Z ∧
      Z * (price false * goodMass - 1/400) ≤ ∑ x ∈ s, (a x).F * (b x).W ∧
      (∑ x ∈ s, ((a x).W * (b x).P + (a x).N * (b x).W)) ≤
        Z * (price true * badMass + 1/400) ∧
      (∑ x ∈ s, ((a x).J * (b x).V + (a x).V * (b x).J)/2) ≤
        Z * (auxPrice * squareMass + 1/400) :=
  correlation_bounds hz

end Disc35

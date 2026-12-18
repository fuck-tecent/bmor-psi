import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SymmetricSums
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.VerifiedBounds
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.GoodSupport
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.PowerSeriesBridge

namespace Disc35

/-- Every element of the discriminant −35 ring is a sum of two irreducibles. -/
theorem allplane35 : AllplaneIrreducible R35 := by
  apply allplane_of_nonzero
  intro z hz
  obtain ⟨X, s, Z, hZ, hl, hu, hd⟩ := three_estimates hz
  obtain ⟨x, _, hx, hy⟩ := Signed.find_pair s (data_of_element X)
    (fun x => data_of_element X (z - x)) model_bounds hZ hl hu hd
  exact ⟨x, z - x, positive_F_irreducible hx, positive_F_irreducible hy, add_sub_cancel _ _⟩

end Disc35

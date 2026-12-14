import Conjectures.Goldbach.Anon16Fermat5p7.Part050
import Conjectures.Goldbach.Anon16Fermat5p7.Part054

namespace Fermat57.DSeptic
open Polynomial Fermat57.Descent
local instance dprimeMumford : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩



theorem mumford_square {A B : ℚ[X]} (hm : A.Monic) (hd : A.natDegree ≤ 3)
    (hdiv : A ∣ septic (5^9) - B^2) :
    IsSquare ((-1:D7Field)^A.natDegree * AdjoinRoot.mk (septic (5^9)) A) :=
  mumford_square_of_good hm hd hdiv (mumford_good hm hdiv)


theorem square_input (A B : ℚ[X]) (hm : A.Monic) (_lo : 1 ≤ A.natDegree)
    (hi : A.natDegree ≤ 3) (_hb : B.natDegree < A.natDegree)
    (hdiv : A ∣ septic (5^9) - B^2) :
    IsSquare (AdjoinRoot.mk (septic (5^9)) ((-1)^A.natDegree*A)) := by
  rw [map_mul,map_pow,map_neg,map_one]
  exact mumford_square hm hi hdiv

end Fermat57.DSeptic

import Conjectures.Goldbach.Anon16Fermat5p7.Part029
import Conjectures.Goldbach.Anon16Fermat5p7.Part034
import Mathlib.NumberTheory.Padics.Complex

namespace Fermat57.DSeptic
open NumberField Polynomial Fermat57.Descent Fermat57.DSeptic.Residue
open scoped NumberField
local instance dprimeForce : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩
local instance twoForce : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem force_square {A B : ℚ[X]} (hm : A.Monic) (hd : A.natDegree ≤ 3)
    (hdiv : A ∣ septic (5^9) - B^2)
    (hg : ∃ s : Bits, ∃ y : D7Field, (-1:D7Field)^A.natDegree *
      AdjoinRoot.mk (septic (5^9)) A = ((rep s:O):D7Field)*y^2) :
    IsSquare ((-1:D7Field)^A.natDegree * AdjoinRoot.mk (septic (5^9)) A) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (2/5 : PadicAlgCl 2) (by decide : 0 < 7)
  have he : 5*r^7=2 := by rw [hr]; norm_num
  apply transport he hg
  rw [map_mul,map_pow,map_neg,map_one,embed_poly]
  exact Fermat57.Dyadic.local_near he hm hd hdiv

end Fermat57.DSeptic

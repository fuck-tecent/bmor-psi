import Conjectures.Goldbach.Anon16Fermat5p7.Part035
import Conjectures.Goldbach.Anon16Fermat5p7.Part049

namespace Fermat57.DSeptic
open NumberField Polynomial Fermat57.Descent IsDedekindDomain
open scoped NumberField
local instance dprimeFinal : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

theorem mumford_square_of_good {A B : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hdiv : A ∣ septic (5^9) - B^2)
    (hv : ∀ v : HeightOneSpectrum (𝓞 D7Field), (70:𝓞 D7Field) ∉ v.asIdeal →
      ∃ z : D7Field, v.valuation D7Field ((-1:D7Field)^A.natDegree *
        AdjoinRoot.mk (septic (5^9)) A) = v.valuation D7Field z ^ 2) :
    IsSquare ((-1:D7Field)^A.natDegree * AdjoinRoot.mk (septic (5^9)) A) :=
  force_square hA hd hdiv (mumford_span hA hdiv hv)


theorem affine_square {x y : ℚ} (hp : y^2 = 4*x^7 + 5^9) :
    IsSquare ((x:D7Field) - u) := by
  have hA := monic_X_sub_C x
  have hd : (X-C x).natDegree ≤ 3 := by rw [natDegree_X_sub_C]; decide
  have hdiv : X-C x ∣ septic (5^9) - (C (y/2))^2 := by
    rw [dvd_iff_isRoot,IsRoot.def,septic,eval_sub,eval_sub,eval_pow,eval_X,
      eval_C,eval_pow,eval_C]
    linear_combination -hp/4
  have he : (-1:D7Field)^(X-C x).natDegree * AdjoinRoot.mk (septic (5^9)) (X-C x) =
      (x:D7Field) - u := by
    rw [natDegree_X_sub_C,pow_one,map_sub,AdjoinRoot.mk_C]
    have hx : AdjoinRoot.of (septic (5^9)) x = (x:D7Field) := by
      let φ : ℚ →+* D7Field := AdjoinRoot.of (septic (5^9))
      simpa only [Rat.cast_id] using (map_ratCast φ x)
    rw [hx,neg_one_mul,neg_sub]
    rfl
  rw [←he]
  apply force_square hA hd hdiv
  rw [he]
  exact affine_span hp

end Fermat57.DSeptic

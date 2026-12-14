import Conjectures.Tfc.Route251.Part3Smooth
namespace GroundTilt
open TfcRoute251
theorem field_integral_equation (c : Fin 5 → ℝ) (h : residual 5 c = 0) :
    field 5 c = KzonalCLM (nsC (field 5 c)) := by
  let W := field 5 c
  have hg := field_spec c
  apply eq_of_toLp_eq
  apply chebBasis.repr.injective
  ext j
  rw [← cf_cont_eq_repr,← cf_cont_eq_repr,cf_Kzonal]
  by_cases hj : j < 5
  · let i : Fin 5 := ⟨j,hj⟩
    have he := congrFun h i
    change cf (ns W) j / ((j:ℝ)+1) - c i = 0 at he
    exact (hg.1 i).trans (sub_eq_zero.mp he).symm
  · apply (eq_div_iff (by positivity : (j:ℝ)+1 ≠ 0)).mpr
    rw [mul_comm]
    exact hg.2 j (by omega)
end GroundTilt

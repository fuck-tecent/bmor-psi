import Conjectures.Goldbach.Anon16Fermat5p13.A033
import Mathlib.Tactic.FieldSimp

/- Adapted from Anon16Fermat5p11.Part055 by bangbangcow. -/
namespace Fermat513.NormCert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem has_power_basis (hd : Module.finrank ℚ K = 13) {x : K} (hx : x^13=2) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 13 ∧ pb.gen = x := by
  have hr : genBasis.gen ^ 13 = 2 := by
    rw [genBasis,AdjoinRoot.powerBasis_gen,root_pow]
  have hh : aeval x (minpoly ℚ genBasis.gen) = 0 := by
    rw [pb_minpoly genBasis genBasis_dim hr,map_sub,map_pow,aeval_X,hx,aeval_C,
      map_ofNat,sub_self]
  let f := genBasis.lift x hh
  have hfd : Module.finrank ℚ (AdjoinRoot binomial) = Module.finrank ℚ K := by
    rw [genBasis.finrank,genBasis_dim,hd]
  have hi : Function.Injective f := f.toRingHom.injective
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd
      (f:=f.toLinearMap)).mp hi
  let e := AlgEquiv.ofBijective f ⟨hi,hs⟩
  refine ⟨genBasis.map e, (genBasis.map_dim e).trans genBasis_dim, ?_⟩
  rw [PowerBasis.map_gen]
  change f genBasis.gen = x
  exact genBasis.lift_gen x hh

theorem twist_to_pure {x : K} (hx : x^13 = -(5^13/4)) :
    (2 * x^6 / 5^6)^13 = 2 := by
  rw [div_pow,mul_pow,←pow_mul,mul_comm 6 13,pow_mul,hx]
  norm_num

theorem pure_to_twist {b : K} (hb : b^13 = 2) : (-5 / b^2)^13 = -(5^13/4) := by
  rw [div_pow,←pow_mul,mul_comm 2 13,pow_mul,hb]
  norm_num

theorem twist_roundtrip {x : K} (hx : x^13 = -(5^13/4)) :
    -5 / (2 * x^6 / 5^6)^2 = x := by
  have hx0 : x ≠ 0 := by intro h; rw [h,zero_pow (by decide : 13 ≠ 0)] at hx; norm_num at hx
  field_simp
  linear_combination -4*hx

end Fermat513.NormCert

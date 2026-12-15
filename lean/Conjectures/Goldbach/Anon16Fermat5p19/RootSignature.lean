import Conjectures.Goldbach.Anon16Fermat5p19.Cluster022
import Conjectures.Goldbach.Anon16Fermat5p19.K19Algebra

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

theorem rootSignature (hd : Module.finrank ℚ K = 19) {x : K} (hx : x^19 = 2) :
    nrRealPlaces K = 1 ∧ nrComplexPlaces K = 9 := by
  have hu := Fermat519.UnitCert.unit_rank hd hx
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces] at hu
  have hs := card_add_two_mul_card_eq_rank K
  omega

theorem analyticData (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^19 = 2) :
    nrRealPlaces K = 1 ∧ nrComplexPlaces K = 9 ∧
      0 < |(discr K:ℝ)| ∧ |(discr K:ℝ)| ≤ 19^19*2^18 := by
  have hx : (b:K)^19 = 2 := by
    rw [RingOfIntegers.coe_eq_algebraMap, ←map_pow, hb, map_ofNat]
  have hs := rootSignature (pb.finrank.trans hd) hx
  refine ⟨hs.1, hs.2, abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)), ?_⟩
  exact_mod_cast Fermat519.NormCert.field_discr_bound pb hd b hgen hb

end
end Fermat519.Mixed


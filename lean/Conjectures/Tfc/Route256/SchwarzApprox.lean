import Conjectures.Tfc.Route256.DensityApproximation
import Conjectures.Tfc.Route256.RadialAssembly
namespace GroundTilt
open TfcRoute251 TfcTf000 CriticalProfile OriginalRearrangement MeasureTheory
theorem radial_approximation : radialApprox := by
  apply radial_approx_of_interfaces
  · intro rho hn h1 h2 hi ε hε
    exact approximate_three (N := 3) (alpha := 1) (a := 4/3) (b := 8/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn h1 h2 hi hε
  · intro f K B R hR hL hB hs
    have mf (p : ENNReal) : MemLp f p (lebesgue 3) := bounded_compact_memLp hL.continuous.aestronglyMeasurable hB hs p
    let v := schwarzRearrangement f
    have rep : IsSymmetricDecreasingRearrangement f v := schwarzRearrangement_spec_of_nonnegative_memLp_two
      (by norm_num) (mf 2) (ae_of_all _ (fun x => (hB x).1))
    exact ⟨v,rep,rep.memLp (by norm_num) (mf _),rep.memLp (by norm_num) (mf _),
      rep.localLq_eq (by norm_num) (mf _),rep.localLq_eq (by norm_num) (mf _),
      (compact_test_schwarz_riesz_data (N := 3) (alpha := 1) (by norm_num) (by norm_num) (by norm_num) hR hL hB hs).2⟩
end GroundTilt

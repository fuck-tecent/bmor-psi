import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.NpsB

/- From KcDeviationWindowPowerManyPairs.NpsAssembly by caciniep, revision 9b400f1bb. -/

namespace KcNPS
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase primeSum kernel unitMean coefficient)

theorem assembly_phi_cont (c : ℝ) : Continuous (fun α : ℝ => phase (-(c * α))) := by
  unfold phase
  fun_prop

theorem reduce_w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  split_ifs
  · exact Real.log_natCast_nonneg p
  · exact le_rfl

end KcNPS

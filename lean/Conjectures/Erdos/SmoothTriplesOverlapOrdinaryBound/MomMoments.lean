import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomCompare
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomPrimeMom
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomKernel
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomFloor

namespace OrdinaryPairInput
open Filter Topology

theorem moments :
    Tendsto (fun X => avg X (target X)) atTop (𝓝 0) ∧
    Tendsto (fun X => avg X (fun n => target X n ^ 2)) atTop (𝓝 (1/24)) := by
  have single (k : ℕ) (hk : 1 ≤ k) :
      Tendsto (oneCount k) atTop (𝓝 (1/(k:ℝ))) := by
    simpa only [sub_add_cancel, zero_add] using
      (one_floor k hk).add (moment_limit moment_est k hk)
  have hd : Tendsto twoCount atTop (𝓝 (1/24)) := by
    have h := moment_limit moment_est 2 (by decide)
    norm_num at h
    simpa only [sub_add_cancel, zero_add] using
      (two_floor h).add (kernel_limit moment_est)
  have h2 := single 2 (by decide)
  have h4 := (single 4 (by decide)).add hd
  norm_num at h2 h4
  apply transfer_moments
  · exact h2.congr' ((eventually_gt_atTop (1:ℝ)).mono fun X hx => (count_one X hx).symm)
  · exact h4.congr' ((eventually_gt_atTop (1:ℝ)).mono fun X hx => (count_two X hx).symm)

end OrdinaryPairInput

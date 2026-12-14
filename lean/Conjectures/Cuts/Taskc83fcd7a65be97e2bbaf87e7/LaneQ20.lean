import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LaneBridge
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q20Joint

namespace QuadAP.LaneBridge

open QuadAP.Q20Word Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven

theorem q20 {q c : ℕ} (hm : Good20 q) (hc : c < size q) (F : Family20 q)
    {thr : ℕ → Bool → ℕ} (hv : ThresholdPages.Certified q (4*width q) thr)
    (ok : Q20Joint.run F c (LaneCheck.batch (4*width q) (N q) thr) = true) :
    Covered q (res q c) := by
  have hq : q ≠ 12 := by unfold Good20 at hm; omega
  have hj : Grid.J0 q = J0 q := by rw [Grid.J0, ite_eq_right hq]; rfl
  have hn : Grid.Count q = 4 * N q := by rw [Grid.Count, ite_eq_right hq]; rfl
  have hw := (dimensions hm).2.2.1
  rw [Q20Joint.run_eq hm hc] at ok
  refine covered hw hn hv (side20 q c)
    (fun _ hp u m => word20_eq hm hc hp F u m)
    (fun _ hp _ hi u m => side20_le hm hc hp hi F u m) ?_ ok
  intro p _ u i _
  rw [hj]
  exact side20_sub q c p u i

end QuadAP.LaneBridge

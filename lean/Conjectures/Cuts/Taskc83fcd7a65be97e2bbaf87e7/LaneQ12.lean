import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LaneBridge
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q12Word

namespace QuadAP.LaneBridge

open QuadAP.Q12Word Even4AP.Q12Mesh

theorem q12 {c : ℕ} (hc : c < 4) {thr : ℕ → Bool → ℕ}
    (hv : ThresholdPages.Certified 12 96 thr)
    (ok : LaneCheck.batch 96 N thr (word12 c) = true) : Covered 12 (res12 c) :=
  covered (by decide : 96 ≤ 96) (by decide : Grid.Count 12 = 4*N) hv (side12 c)
    (fun _ hp u m => word12_eq hc hp u m)
    (fun _ hp _ hi u m => side12_le hc hp hi u m)
    (fun p _ u i _ => side12_sub c p u i) ok

end QuadAP.LaneBridge

import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3CD
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod11B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kFine3_c0 : PLift (checkFinePreOne 2 (kcsF2_v.getD []) (kLogD_v.getD []) f3_k2_v f3_k3_v f3_k4_v f3_c1567_v 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kFine3_c1 : PLift (checkFinePreOne 2 (kcsF2_v.getD []) (kLogD_v.getD []) f3_k2_v f3_k3_v f3_k4_v f3_c1567_v 1 = true) := ⟨by decide +kernel⟩

end
end Certs
end F260

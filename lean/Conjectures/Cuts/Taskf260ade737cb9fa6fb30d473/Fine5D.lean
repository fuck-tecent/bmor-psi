import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5C
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3E
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod23C

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kFine5_c0 : PLift (checkFinePreOne 1 (kcsF4_v.getD []) (kLogD_v.getD []) f5_k2_v f5_k3_v f5_k4_v f5_c1567_v 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kFine5_c1 : PLift (checkFinePreOne 1 (kcsF4_v.getD []) (kLogD_v.getD []) f5_k2_v f5_k3_v f5_k4_v f5_c1567_v 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kFine5_c2 : PLift (checkFinePreOne 1 (kcsF4_v.getD []) (kLogD_v.getD []) f5_k2_v f5_k3_v f5_k4_v f5_c1567_v 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kFine5_c3 : PLift (checkFinePreOne 1 (kcsF4_v.getD []) (kLogD_v.getD []) f5_k2_v f5_k3_v f5_k4_v f5_c1567_v 3 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260

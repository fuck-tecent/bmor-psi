import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Algebra
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q100Blocks

namespace Even4AP.Q100FacP1M5
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 100 := by simp [Even4AP.Good20]
private theorem hp : 1 < signOrder 100 := by decide
private theorem hm : 5 < modeCount 100 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box1 : {v : ℕ // v = packedInitial20 hq 1 5 Q100Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def layer1 : LayerEven 100 1 5 1 :=
  fromPackedInitial20 hq 1 5 Q100Hist.c1 box1.val box1.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputs20 hq hm layer1 layer1 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 100 1 5 2 :=
  fromPacked20 hq hp hm layer1 layer1 true (fun _ => rfl) box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs20 hq hm layer1 layer2 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 100 1 5 3 :=
  fromPacked20 hq hp hm layer1 layer2 false (fun h => Bool.noConfusion h) box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 100 1 5 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 100 1 5 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 100 1 5 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 100 1 5 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q100FacP1M5

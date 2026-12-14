import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Algebra
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q80Blocks

namespace Even4AP.Q80FacP0M2
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 80 := by simp [Even4AP.Good20]
private theorem hp : 0 < signOrder 80 := by decide
private theorem hm : 2 < modeCount 80 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 0 2 hm Q80Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 80 0 2 2 :=
  fromPackedFrom1 hq 0 2 hp hm Q80Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q80Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 80 0 2 3 :=
  fromPacked1With hq hp hm Q80Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 80 0 2 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 80 0 2 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 80 0 2 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 80 0 2 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q80FacP0M2

namespace Even4AP.Q80FacP0M5
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 80 := by simp [Even4AP.Good20]
private theorem hp : 0 < signOrder 80 := by decide
private theorem hm : 5 < modeCount 80 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 0 5 hm Q80Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 80 0 5 2 :=
  fromPackedFrom1 hq 0 5 hp hm Q80Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q80Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 80 0 5 3 :=
  fromPacked1With hq hp hm Q80Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 80 0 5 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 80 0 5 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 80 0 5 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 80 0 5 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q80FacP0M5

namespace Even4AP.Q80FacP0M7
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 80 := by simp [Even4AP.Good20]
private theorem hp : 0 < signOrder 80 := by decide
private theorem hm : 7 < modeCount 80 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 0 7 hm Q80Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 80 0 7 2 :=
  fromPackedFrom1 hq 0 7 hp hm Q80Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q80Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 80 0 7 3 :=
  fromPacked1With hq hp hm Q80Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 80 0 7 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 80 0 7 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 80 0 7 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 80 0 7 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q80FacP0M7

namespace Even4AP.Q80FacP0M9
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 80 := by simp [Even4AP.Good20]
private theorem hp : 0 < signOrder 80 := by decide
private theorem hm : 9 < modeCount 80 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 0 9 hm Q80Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 80 0 9 2 :=
  fromPackedFrom1 hq 0 9 hp hm Q80Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q80Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 80 0 9 3 :=
  fromPacked1With hq hp hm Q80Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 80 0 9 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 80 0 9 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 80 0 9 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 80 0 9 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q80FacP0M9

namespace Even4AP.Q80FacP1M2
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 80 := by simp [Even4AP.Good20]
private theorem hp : 1 < signOrder 80 := by decide
private theorem hm : 2 < modeCount 80 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 1 2 hm Q80Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 80 1 2 2 :=
  fromPackedFrom1 hq 1 2 hp hm Q80Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q80Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 80 1 2 3 :=
  fromPacked1With hq hp hm Q80Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 80 1 2 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 80 1 2 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 80 1 2 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 80 1 2 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q80FacP1M2

namespace Even4AP.Q80FacP1M6
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 80 := by simp [Even4AP.Good20]
private theorem hp : 1 < signOrder 80 := by decide
private theorem hm : 6 < modeCount 80 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 1 6 hm Q80Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 80 1 6 2 :=
  fromPackedFrom1 hq 1 6 hp hm Q80Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q80Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 80 1 6 3 :=
  fromPacked1With hq hp hm Q80Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 80 1 6 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 80 1 6 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 80 1 6 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 80 1 6 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q80FacP1M6

namespace Even4AP.Q80FacP1M8
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 80 := by simp [Even4AP.Good20]
private theorem hp : 1 < signOrder 80 := by decide
private theorem hm : 8 < modeCount 80 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 1 8 hm Q80Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 80 1 8 2 :=
  fromPackedFrom1 hq 1 8 hp hm Q80Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q80Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 80 1 8 3 :=
  fromPacked1With hq hp hm Q80Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 80 1 8 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 80 1 8 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 80 1 8 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 80 1 8 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q80FacP1M8

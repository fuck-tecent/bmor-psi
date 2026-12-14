import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Algebra
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q52Blocks

namespace Even4AP.Q52FacP0M0
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 52 := by simp [Even4AP.Good20]
private theorem hp : 0 < signOrder 52 := by decide
private theorem hm : 0 < modeCount 52 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 0 0 hm Q52Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 52 0 0 2 :=
  fromPackedFrom1 hq 0 0 hp hm Q52Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q52Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 52 0 0 3 :=
  fromPacked1With hq hp hm Q52Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 52 0 0 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 52 0 0 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 52 0 0 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 52 0 0 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q52FacP0M0

namespace Even4AP.Q52FacP0M2
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 52 := by simp [Even4AP.Good20]
private theorem hp : 0 < signOrder 52 := by decide
private theorem hm : 2 < modeCount 52 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 0 2 hm Q52Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 52 0 2 2 :=
  fromPackedFrom1 hq 0 2 hp hm Q52Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q52Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 52 0 2 3 :=
  fromPacked1With hq hp hm Q52Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 52 0 2 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 52 0 2 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 52 0 2 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 52 0 2 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q52FacP0M2

namespace Even4AP.Q52FacP0M4
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 52 := by simp [Even4AP.Good20]
private theorem hp : 0 < signOrder 52 := by decide
private theorem hm : 4 < modeCount 52 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 0 4 hm Q52Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 52 0 4 2 :=
  fromPackedFrom1 hq 0 4 hp hm Q52Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q52Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 52 0 4 3 :=
  fromPacked1With hq hp hm Q52Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 52 0 4 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 52 0 4 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 52 0 4 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 52 0 4 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q52FacP0M4

namespace Even4AP.Q52FacP0M5
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 52 := by simp [Even4AP.Good20]
private theorem hp : 0 < signOrder 52 := by decide
private theorem hm : 5 < modeCount 52 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 0 5 hm Q52Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 52 0 5 2 :=
  fromPackedFrom1 hq 0 5 hp hm Q52Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q52Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 52 0 5 3 :=
  fromPacked1With hq hp hm Q52Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 52 0 5 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 52 0 5 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 52 0 5 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 52 0 5 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q52FacP0M5

namespace Even4AP.Q52FacP1M0
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 52 := by simp [Even4AP.Good20]
private theorem hp : 1 < signOrder 52 := by decide
private theorem hm : 0 < modeCount 52 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 1 0 hm Q52Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 52 1 0 2 :=
  fromPackedFrom1 hq 1 0 hp hm Q52Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q52Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 52 1 0 3 :=
  fromPacked1With hq hp hm Q52Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 52 1 0 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 52 1 0 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 52 1 0 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 52 1 0 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q52FacP1M0

namespace Even4AP.Q52FacP1M3
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

private theorem hq : Even4AP.Good20 52 := by simp [Even4AP.Good20]
private theorem hp : 1 < signOrder 52 := by decide
private theorem hm : 3 < modeCount 52 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq 1 3 hm Q52Hist.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : LayerEven 52 1 3 2 :=
  fromPackedFrom1 hq 1 3 hp hm Q52Hist.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hm Q52Hist.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : LayerEven 52 1 3 3 :=
  fromPacked1With hq hp hm Q52Hist.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : LayerEven 52 1 3 4 :=
  fromPacked20 hq hp hm layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs20 hq hm layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : LayerEven 52 1 3 5 :=
  fromPacked20 hq hp hm layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : LayerEven 52 1 3 6 :=
  fromPacked20 hq hp hm layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs20 hq hm layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : LayerEven 52 1 3 7 :=
  fromPacked20 hq hp hm layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end Even4AP.Q52FacP1M3

import Conjectures.Cuts.Task1e6f865cb896baafce502f88.AlgebraC2Cm
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q39Base

namespace CompositeAP.Q39FacP0D4
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq : CompositeAP.Good 39 := by decide
private theorem hd : 4 ∣ halfSize 39 := by decide
noncomputable abbrev chart := table2 hq false hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false hd Q39Base.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : Layer2 chart 2 :=
  fromPackedFrom1 hq false hd Q39Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q39Base.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : Layer2 chart 3 :=
  fromPacked1With hq hd Q39Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : Layer2 chart 4 :=
  fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : Layer2 chart 5 :=
  fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : Layer2 chart 6 :=
  fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : Layer2 chart 7 :=
  fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end CompositeAP.Q39FacP0D4

namespace CompositeAP.Q39FacP1D4
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq : CompositeAP.Good 39 := by decide
private theorem hd : 4 ∣ halfSize 39 := by decide
noncomputable abbrev chart := table2 hq true hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq true hd Q39Base.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : Layer2 chart 2 :=
  fromPackedFrom1 hq true hd Q39Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q39Base.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : Layer2 chart 3 :=
  fromPacked1With hq hd Q39Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : Layer2 chart 4 :=
  fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : Layer2 chart 5 :=
  fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : Layer2 chart 6 :=
  fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : Layer2 chart 7 :=
  fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end CompositeAP.Q39FacP1D4

namespace CompositeAP.Q39FacP0D6
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq : CompositeAP.Good 39 := by decide
private theorem hd : 6 ∣ halfSize 39 := by decide
noncomputable abbrev chart := table2 hq false hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false hd Q39Base.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : Layer2 chart 2 :=
  fromPackedFrom1 hq false hd Q39Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q39Base.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : Layer2 chart 3 :=
  fromPacked1With hq hd Q39Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : Layer2 chart 4 :=
  fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : Layer2 chart 5 :=
  fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : Layer2 chart 6 :=
  fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : Layer2 chart 7 :=
  fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end CompositeAP.Q39FacP0D6

namespace CompositeAP.Q39FacP1D6
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq : CompositeAP.Good 39 := by decide
private theorem hd : 6 ∣ halfSize 39 := by decide
noncomputable abbrev chart := table2 hq true hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq true hd Q39Base.c1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : Layer2 chart 2 :=
  fromPackedFrom1 hq true hd Q39Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q39Base.c1 layer2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : Layer2 chart 3 :=
  fromPacked1With hq hd Q39Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : Layer2 chart 4 :=
  fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : Layer2 chart 5 :=
  fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : Layer2 chart 6 :=
  fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : Layer2 chart 7 :=
  fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end CompositeAP.Q39FacP1D6

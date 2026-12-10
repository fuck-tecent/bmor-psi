import Conjectures.Cuts.Task1e6f865cb896baafce502f88.AlgebraC2Cm
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q35Base

namespace CompositeAP.Q35FacP0D12
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq : CompositeAP.Good 35 := by decide
private theorem hd : 12 ∣ halfSize 35 := by decide
noncomputable abbrev chart := table2 hq false hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init0 : {v : ℕ // v = initialWord2 hq false hd Q35Base.c1 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init1 : {v : ℕ // v = initialWord2 hq false hd Q35Base.c1 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init2 : {v : ℕ // v = initialWord2 hq false hd Q35Base.c1 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init3 : {v : ℕ // v = initialWord2 hq false hd Q35Base.c1 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def initVal : Fin (Nat.totient 12) → ℕ
  | ⟨0, _⟩ => init0.val
  | ⟨1, _⟩ => init1.val
  | ⟨2, _⟩ => init2.val
  | ⟨3, _⟩ => init3.val

noncomputable def layer1 : Layer2 chart 1 :=
  initialCached2 hq false hd Q35Base.c1 initVal (by
    intro ⟨r, hr⟩
    change r < 4 at hr
    interval_cases r
    · exact init0.property
    · exact init1.property
    · exact init2.property
    · exact init3.property
  )

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputs2 hq hd layer1 layer1 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : Layer2 chart 2 :=
  fromPacked2 hq hd layer1 layer1 true (fun _ => rfl) box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs2 hq hd layer1 layer2 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : Layer2 chart 3 :=
  fromPacked2 hq hd layer1 layer2 false (fun h => Bool.noConfusion h) box3.val box3.property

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

end CompositeAP.Q35FacP0D12

namespace CompositeAP.Q35FacP1D12
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq : CompositeAP.Good 35 := by decide
private theorem hd : 12 ∣ halfSize 35 := by decide
noncomputable abbrev chart := table2 hq true hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init0 : {v : ℕ // v = initialWord2 hq true hd Q35Base.c1 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init1 : {v : ℕ // v = initialWord2 hq true hd Q35Base.c1 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init2 : {v : ℕ // v = initialWord2 hq true hd Q35Base.c1 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init3 : {v : ℕ // v = initialWord2 hq true hd Q35Base.c1 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def initVal : Fin (Nat.totient 12) → ℕ
  | ⟨0, _⟩ => init0.val
  | ⟨1, _⟩ => init1.val
  | ⟨2, _⟩ => init2.val
  | ⟨3, _⟩ => init3.val

noncomputable def layer1 : Layer2 chart 1 :=
  initialCached2 hq true hd Q35Base.c1 initVal (by
    intro ⟨r, hr⟩
    change r < 4 at hr
    interval_cases r
    · exact init0.property
    · exact init1.property
    · exact init2.property
    · exact init3.property
  )

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputs2 hq hd layer1 layer1 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer2 : Layer2 chart 2 :=
  fromPacked2 hq hd layer1 layer1 true (fun _ => rfl) box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs2 hq hd layer1 layer2 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer3 : Layer2 chart 3 :=
  fromPacked2 hq hd layer1 layer2 false (fun h => Bool.noConfusion h) box3.val box3.property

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

end CompositeAP.Q35FacP1D12

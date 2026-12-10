import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q45FacF1

namespace CompositeAP.Q45FacP1D12
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq2 : CompositeAP.Good 45 := by decide
private theorem hd2 : 12 ∣ halfSize 45 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t0 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t1 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t2 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t3 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t4 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 4} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t5 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 5} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t6 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 6} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def s3Val : ℕ → ℕ
  | 0 => s3t0.val
  | 1 => s3t1.val
  | 2 => s3t2.val
  | 3 => s3t3.val
  | 4 => s3t4.val
  | 5 => s3t5.val
  | 6 => s3t6.val
  | _ => 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o3r0 : {v : ℕ // v = output2 hq2 hd2 3 0 s3Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o3r1 : {v : ℕ // v = output2 hq2 hd2 3 1 s3Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o3r2 : {v : ℕ // v = output2 hq2 hd2 3 2 s3Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o3r3 : {v : ℕ // v = output2 hq2 hd2 3 3 s3Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def o3Val : Fin (Nat.totient 12) → ℕ
  | ⟨0, _⟩ => o3r0.val
  | ⟨1, _⟩ => o3r1.val
  | ⟨2, _⟩ => o3r2.val
  | ⟨3, _⟩ => o3r3.val

noncomputable def layer3 : Layer2 chart 3 :=
  fromSamples2 hq2 hd2 layer1 layer2 false (fun h => Bool.noConfusion h) s3Val (by
    intro t ht
    change t < 7 at ht
    interval_cases t
    · exact s3t0.property
    · exact s3t1.property
    · exact s3t2.property
    · exact s3t3.property
    · exact s3t4.property
    · exact s3t5.property
    · exact s3t6.property
  ) o3Val (by
    intro ⟨r, hr⟩
    change r < 4 at hr
    interval_cases r
    · exact o3r0.property
    · exact o3r1.property
    · exact o3r2.property
    · exact o3r3.property
  )

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq2 hd2 layer2 layer2 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer4 : Layer2 chart 4 :=
  fromPacked2 hq2 hd2 layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq2 hd2 layer2 layer3 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer5 : Layer2 chart 5 :=
  fromPacked2 hq2 hd2 layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq2 hd2 layer3 layer3 true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer6 : Layer2 chart 6 :=
  fromPacked2 hq2 hd2 layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq2 hd2 layer3 layer4 false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def layer7 : Layer2 chart 7 :=
  fromPacked2 hq2 hd2 layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end CompositeAP.Q45FacP1D12

import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q51FacC1

namespace CompositeAP.Q51FacP0D16
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq2 : CompositeAP.Good 51 := by decide
private theorem hd2 : 16 ∣ halfSize 51 := by decide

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t7 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 7} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t8 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 8} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t9 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 9} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t10 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 10} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t11 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 11} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t12 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 12} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t13 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 13} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s3t14 : {v : ℕ // v = point2 hq2 hd2 layer1 layer2 false 14} := by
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
  | 7 => s3t7.val
  | 8 => s3t8.val
  | 9 => s3t9.val
  | 10 => s3t10.val
  | 11 => s3t11.val
  | 12 => s3t12.val
  | 13 => s3t13.val
  | 14 => s3t14.val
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o3r4 : {v : ℕ // v = output2 hq2 hd2 3 4 s3Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o3r5 : {v : ℕ // v = output2 hq2 hd2 3 5 s3Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o3r6 : {v : ℕ // v = output2 hq2 hd2 3 6 s3Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o3r7 : {v : ℕ // v = output2 hq2 hd2 3 7 s3Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def o3Val : Fin (Nat.totient 16) → ℕ
  | ⟨0, _⟩ => o3r0.val
  | ⟨1, _⟩ => o3r1.val
  | ⟨2, _⟩ => o3r2.val
  | ⟨3, _⟩ => o3r3.val
  | ⟨4, _⟩ => o3r4.val
  | ⟨5, _⟩ => o3r5.val
  | ⟨6, _⟩ => o3r6.val
  | ⟨7, _⟩ => o3r7.val

noncomputable def layer3 : Layer2 chart 3 :=
  fromSamples2 hq2 hd2 layer1 layer2 false (fun h => Bool.noConfusion h) s3Val (by
    intro t ht
    change t < 15 at ht
    interval_cases t
    · exact s3t0.property
    · exact s3t1.property
    · exact s3t2.property
    · exact s3t3.property
    · exact s3t4.property
    · exact s3t5.property
    · exact s3t6.property
    · exact s3t7.property
    · exact s3t8.property
    · exact s3t9.property
    · exact s3t10.property
    · exact s3t11.property
    · exact s3t12.property
    · exact s3t13.property
    · exact s3t14.property
  ) o3Val (by
    intro ⟨r, hr⟩
    change r < 8 at hr
    interval_cases r
    · exact o3r0.property
    · exact o3r1.property
    · exact o3r2.property
    · exact o3r3.property
    · exact o3r4.property
    · exact o3r5.property
    · exact o3r6.property
    · exact o3r7.property
  )

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t0 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t1 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t2 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t3 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t4 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 4} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t5 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 5} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t6 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 6} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t7 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 7} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t8 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 8} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t9 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 9} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t10 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 10} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t11 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 11} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t12 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 12} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t13 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 13} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s4t14 : {v : ℕ // v = point2 hq2 hd2 layer2 layer2 true 14} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def s4Val : ℕ → ℕ
  | 0 => s4t0.val
  | 1 => s4t1.val
  | 2 => s4t2.val
  | 3 => s4t3.val
  | 4 => s4t4.val
  | 5 => s4t5.val
  | 6 => s4t6.val
  | 7 => s4t7.val
  | 8 => s4t8.val
  | 9 => s4t9.val
  | 10 => s4t10.val
  | 11 => s4t11.val
  | 12 => s4t12.val
  | 13 => s4t13.val
  | 14 => s4t14.val
  | _ => 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o4r0 : {v : ℕ // v = output2 hq2 hd2 4 0 s4Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o4r1 : {v : ℕ // v = output2 hq2 hd2 4 1 s4Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o4r2 : {v : ℕ // v = output2 hq2 hd2 4 2 s4Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o4r3 : {v : ℕ // v = output2 hq2 hd2 4 3 s4Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o4r4 : {v : ℕ // v = output2 hq2 hd2 4 4 s4Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o4r5 : {v : ℕ // v = output2 hq2 hd2 4 5 s4Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o4r6 : {v : ℕ // v = output2 hq2 hd2 4 6 s4Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o4r7 : {v : ℕ // v = output2 hq2 hd2 4 7 s4Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def o4Val : Fin (Nat.totient 16) → ℕ
  | ⟨0, _⟩ => o4r0.val
  | ⟨1, _⟩ => o4r1.val
  | ⟨2, _⟩ => o4r2.val
  | ⟨3, _⟩ => o4r3.val
  | ⟨4, _⟩ => o4r4.val
  | ⟨5, _⟩ => o4r5.val
  | ⟨6, _⟩ => o4r6.val
  | ⟨7, _⟩ => o4r7.val

noncomputable def layer4 : Layer2 chart 4 :=
  fromSamples2 hq2 hd2 layer2 layer2 true (fun _ => rfl) s4Val (by
    intro t ht
    change t < 15 at ht
    interval_cases t
    · exact s4t0.property
    · exact s4t1.property
    · exact s4t2.property
    · exact s4t3.property
    · exact s4t4.property
    · exact s4t5.property
    · exact s4t6.property
    · exact s4t7.property
    · exact s4t8.property
    · exact s4t9.property
    · exact s4t10.property
    · exact s4t11.property
    · exact s4t12.property
    · exact s4t13.property
    · exact s4t14.property
  ) o4Val (by
    intro ⟨r, hr⟩
    change r < 8 at hr
    interval_cases r
    · exact o4r0.property
    · exact o4r1.property
    · exact o4r2.property
    · exact o4r3.property
    · exact o4r4.property
    · exact o4r5.property
    · exact o4r6.property
    · exact o4r7.property
  )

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

end CompositeAP.Q51FacP0D16

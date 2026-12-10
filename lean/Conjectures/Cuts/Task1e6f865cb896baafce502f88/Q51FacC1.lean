import Conjectures.Cuts.Task1e6f865cb896baafce502f88.AlgebraC2Cm
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q51Base

namespace CompositeAP.Q51FacP0D16
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq : CompositeAP.Good 51 := by decide
private theorem hd : 16 ∣ halfSize 51 := by decide
noncomputable abbrev chart := table2 hq false hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init0 : {v : ℕ // v = initialWord2 hq false hd Q51Base.c1 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init1 : {v : ℕ // v = initialWord2 hq false hd Q51Base.c1 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init2 : {v : ℕ // v = initialWord2 hq false hd Q51Base.c1 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init3 : {v : ℕ // v = initialWord2 hq false hd Q51Base.c1 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init4 : {v : ℕ // v = initialWord2 hq false hd Q51Base.c1 4} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init5 : {v : ℕ // v = initialWord2 hq false hd Q51Base.c1 5} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init6 : {v : ℕ // v = initialWord2 hq false hd Q51Base.c1 6} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init7 : {v : ℕ // v = initialWord2 hq false hd Q51Base.c1 7} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def initVal : Fin (Nat.totient 16) → ℕ
  | ⟨0, _⟩ => init0.val
  | ⟨1, _⟩ => init1.val
  | ⟨2, _⟩ => init2.val
  | ⟨3, _⟩ => init3.val
  | ⟨4, _⟩ => init4.val
  | ⟨5, _⟩ => init5.val
  | ⟨6, _⟩ => init6.val
  | ⟨7, _⟩ => init7.val

noncomputable def layer1 : Layer2 chart 1 :=
  initialCached2 hq false hd Q51Base.c1 initVal (by
    intro ⟨r, hr⟩
    change r < 8 at hr
    interval_cases r
    · exact init0.property
    · exact init1.property
    · exact init2.property
    · exact init3.property
    · exact init4.property
    · exact init5.property
    · exact init6.property
    · exact init7.property
  )

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t0 : {v : ℕ // v = point2 hq hd layer1 layer1 true 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t1 : {v : ℕ // v = point2 hq hd layer1 layer1 true 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t2 : {v : ℕ // v = point2 hq hd layer1 layer1 true 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t3 : {v : ℕ // v = point2 hq hd layer1 layer1 true 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t4 : {v : ℕ // v = point2 hq hd layer1 layer1 true 4} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t5 : {v : ℕ // v = point2 hq hd layer1 layer1 true 5} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t6 : {v : ℕ // v = point2 hq hd layer1 layer1 true 6} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t7 : {v : ℕ // v = point2 hq hd layer1 layer1 true 7} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t8 : {v : ℕ // v = point2 hq hd layer1 layer1 true 8} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t9 : {v : ℕ // v = point2 hq hd layer1 layer1 true 9} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t10 : {v : ℕ // v = point2 hq hd layer1 layer1 true 10} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t11 : {v : ℕ // v = point2 hq hd layer1 layer1 true 11} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t12 : {v : ℕ // v = point2 hq hd layer1 layer1 true 12} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t13 : {v : ℕ // v = point2 hq hd layer1 layer1 true 13} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def s2t14 : {v : ℕ // v = point2 hq hd layer1 layer1 true 14} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def s2Val : ℕ → ℕ
  | 0 => s2t0.val
  | 1 => s2t1.val
  | 2 => s2t2.val
  | 3 => s2t3.val
  | 4 => s2t4.val
  | 5 => s2t5.val
  | 6 => s2t6.val
  | 7 => s2t7.val
  | 8 => s2t8.val
  | 9 => s2t9.val
  | 10 => s2t10.val
  | 11 => s2t11.val
  | 12 => s2t12.val
  | 13 => s2t13.val
  | 14 => s2t14.val
  | _ => 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o2r0 : {v : ℕ // v = output2 hq hd 2 0 s2Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o2r1 : {v : ℕ // v = output2 hq hd 2 1 s2Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o2r2 : {v : ℕ // v = output2 hq hd 2 2 s2Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o2r3 : {v : ℕ // v = output2 hq hd 2 3 s2Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o2r4 : {v : ℕ // v = output2 hq hd 2 4 s2Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o2r5 : {v : ℕ // v = output2 hq hd 2 5 s2Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o2r6 : {v : ℕ // v = output2 hq hd 2 6 s2Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o2r7 : {v : ℕ // v = output2 hq hd 2 7 s2Val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def o2Val : Fin (Nat.totient 16) → ℕ
  | ⟨0, _⟩ => o2r0.val
  | ⟨1, _⟩ => o2r1.val
  | ⟨2, _⟩ => o2r2.val
  | ⟨3, _⟩ => o2r3.val
  | ⟨4, _⟩ => o2r4.val
  | ⟨5, _⟩ => o2r5.val
  | ⟨6, _⟩ => o2r6.val
  | ⟨7, _⟩ => o2r7.val

noncomputable def layer2 : Layer2 chart 2 :=
  fromSamples2 hq hd layer1 layer1 true (fun _ => rfl) s2Val (by
    intro t ht
    change t < 15 at ht
    interval_cases t
    · exact s2t0.property
    · exact s2t1.property
    · exact s2t2.property
    · exact s2t3.property
    · exact s2t4.property
    · exact s2t5.property
    · exact s2t6.property
    · exact s2t7.property
    · exact s2t8.property
    · exact s2t9.property
    · exact s2t10.property
    · exact s2t11.property
    · exact s2t12.property
    · exact s2t13.property
    · exact s2t14.property
  ) o2Val (by
    intro ⟨r, hr⟩
    change r < 8 at hr
    interval_cases r
    · exact o2r0.property
    · exact o2r1.property
    · exact o2r2.property
    · exact o2r3.property
    · exact o2r4.property
    · exact o2r5.property
    · exact o2r6.property
    · exact o2r7.property
  )

end CompositeAP.Q51FacP0D16

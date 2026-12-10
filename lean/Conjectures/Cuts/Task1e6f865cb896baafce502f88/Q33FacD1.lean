import Conjectures.Cuts.Task1e6f865cb896baafce502f88.AlgebraC2Cm
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q33Base

namespace CompositeAP.Q33FacP0D10
open CompositeAP.Group2 CompositeAP.Cyclo2 CompositeAP.FactorCyclo2

private theorem hq : CompositeAP.Good 33 := by decide
private theorem hd : 10 ∣ halfSize 33 := by decide
noncomputable abbrev chart := table2 hq false hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init0 : {v : ℕ // v = initialWord2 hq false hd Q33Base.c1 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init1 : {v : ℕ // v = initialWord2 hq false hd Q33Base.c1 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init2 : {v : ℕ // v = initialWord2 hq false hd Q33Base.c1 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def init3 : {v : ℕ // v = initialWord2 hq false hd Q33Base.c1 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def initVal : Fin (Nat.totient 10) → ℕ
  | ⟨0, _⟩ => init0.val
  | ⟨1, _⟩ => init1.val
  | ⟨2, _⟩ => init2.val
  | ⟨3, _⟩ => init3.val

noncomputable def layer1 : Layer2 chart 1 :=
  initialCached2 hq false hd Q33Base.c1 initVal (by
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

private noncomputable def s2Val : ℕ → ℕ
  | 0 => s2t0.val
  | 1 => s2t1.val
  | 2 => s2t2.val
  | 3 => s2t3.val
  | 4 => s2t4.val
  | 5 => s2t5.val
  | 6 => s2t6.val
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

private noncomputable def o2Val : Fin (Nat.totient 10) → ℕ
  | ⟨0, _⟩ => o2r0.val
  | ⟨1, _⟩ => o2r1.val
  | ⟨2, _⟩ => o2r2.val
  | ⟨3, _⟩ => o2r3.val

noncomputable def layer2 : Layer2 chart 2 :=
  fromSamples2 hq hd layer1 layer1 true (fun _ => rfl) s2Val (by
    intro t ht
    change t < 7 at ht
    interval_cases t
    · exact s2t0.property
    · exact s2t1.property
    · exact s2t2.property
    · exact s2t3.property
    · exact s2t4.property
    · exact s2t5.property
    · exact s2t6.property
  ) o2Val (by
    intro ⟨r, hr⟩
    change r < 4 at hr
    interval_cases r
    · exact o2r0.property
    · exact o2r1.property
    · exact o2r2.property
    · exact o2r3.property
  )

end CompositeAP.Q33FacP0D10

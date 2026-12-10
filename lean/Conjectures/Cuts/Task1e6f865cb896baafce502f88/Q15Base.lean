import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q15Blocks

namespace CompositeAP.Q15Base

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word0 : {v : ℕ // v = Q15Hist.base.data (CompositeAP.width 15) 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word1 : {v : ℕ // v = Q15Hist.base.data (CompositeAP.width 15) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word2 : {v : ℕ // v = Q15Hist.base.data (CompositeAP.width 15) 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word3 : {v : ℕ // v = Q15Hist.base.data (CompositeAP.width 15) 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word4 : {v : ℕ // v = Q15Hist.base.data (CompositeAP.width 15) 4} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word5 : {v : ℕ // v = Q15Hist.base.data (CompositeAP.width 15) 5} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word6 : {v : ℕ // v = Q15Hist.base.data (CompositeAP.width 15) 6} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word7 : {v : ℕ // v = Q15Hist.base.data (CompositeAP.width 15) 7} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def c1Val : ℕ → ℕ
  | 0 => c1Word0.val
  | 1 => c1Word1.val
  | 2 => c1Word2.val
  | 3 => c1Word3.val
  | 4 => c1Word4.val
  | 5 => c1Word5.val
  | 6 => c1Word6.val
  | 7 => c1Word7.val
  | _ => 0

noncomputable def c1 : ClassProduct2.Rows2 15 1 :=
  ClassProduct2.startRows2 (by decide) Q15Hist.base c1Val (by
    intro c hc
    change c < 8 at hc
    interval_cases c
    · exact c1Word0.property
    · exact c1Word1.property
    · exact c1Word2.property
    · exact c1Word3.property
    · exact c1Word4.property
    · exact c1Word5.property
    · exact c1Word6.property
    · exact c1Word7.property
  )

end CompositeAP.Q15Base

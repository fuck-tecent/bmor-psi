import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q5Hist

namespace AP3361.Q5Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

theorem allowed : Allowed 5 := by decide

noncomputable def seed : Layer 5 1 := input allowed Q5Hist.root (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b0 : Batch (seed.data) 0 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b1 : Batch (seed.data) 1 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b2 : Batch (seed.data) 2 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b3 : Batch (seed.data) 3 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols1 : Table (seed.data) 0 4 := PrimeCache.table (PrimeCache.append (PrimeCache.append cols1b0 cols1b1) (PrimeCache.append cols1b2 cols1b3))

noncomputable def layer1 : Layer 5 1 := PrimeCache.cache seed cols1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b0 : Batch (PrimeCompact.node allowed layer1 layer1) 0 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b4 : Batch (PrimeCompact.node allowed layer1 layer1) 4 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts2 : Batch (PrimeCompact.node allowed layer1 layer1) 0 7 := (PrimeCache.append pts2b0 pts2b4)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias2 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts2)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw2 : Layer 5 2 := PrimeCompact.restore pts2 bias2

end AP3361.Q5Powers

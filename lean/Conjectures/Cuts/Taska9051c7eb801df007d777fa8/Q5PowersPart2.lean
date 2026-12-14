import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q5PowersPart1

namespace AP3361.Q5Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b0 : Batch (raw2.data) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b2 : Batch (raw2.data) 2 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols2 : Table (raw2.data) 0 4 := PrimeCache.table (PrimeCache.append cols2b0 cols2b2)

noncomputable def layer2 : Layer 5 2 := PrimeCache.cache raw2 cols2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b0 : Batch (PrimeCompact.node allowed layer1 layer2) 0 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b4 : Batch (PrimeCompact.node allowed layer1 layer2) 4 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts3 : Batch (PrimeCompact.node allowed layer1 layer2) 0 7 := (PrimeCache.append pts3b0 pts3b4)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias3 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts3)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw3 : Layer 5 3 := PrimeCompact.restore pts3 bias3

end AP3361.Q5Powers

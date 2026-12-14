import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q19PowersPart1

namespace AP3361.Q19Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b2 : Batch (raw2.data) 2 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b4 : Batch (raw2.data) 4 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b6 : Batch (raw2.data) 6 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b8 : Batch (raw2.data) 8 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b10 : Batch (raw2.data) 10 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b12 : Batch (raw2.data) 12 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b14 : Batch (raw2.data) 14 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b16 : Batch (raw2.data) 16 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols2 : Table (raw2.data) 0 18 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols2b0 cols2b2) (PrimeCache.append cols2b4 cols2b6)) (PrimeCache.append (PrimeCache.append cols2b8 cols2b10) (PrimeCache.append cols2b12 cols2b14))) cols2b16)

noncomputable def layer2 : Layer 19 2 := PrimeCache.cache raw2 cols2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b0 : Batch (PrimeCompact.node allowed layer1 layer2) 0 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b4 : Batch (PrimeCompact.node allowed layer1 layer2) 4 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b8 : Batch (PrimeCompact.node allowed layer1 layer2) 8 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b12 : Batch (PrimeCompact.node allowed layer1 layer2) 12 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b16 : Batch (PrimeCompact.node allowed layer1 layer2) 16 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b20 : Batch (PrimeCompact.node allowed layer1 layer2) 20 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b24 : Batch (PrimeCompact.node allowed layer1 layer2) 24 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b28 : Batch (PrimeCompact.node allowed layer1 layer2) 28 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b32 : Batch (PrimeCompact.node allowed layer1 layer2) 32 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts3 : Batch (PrimeCompact.node allowed layer1 layer2) 0 35 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts3b0 pts3b4) (PrimeCache.append pts3b8 pts3b12)) (PrimeCache.append (PrimeCache.append pts3b16 pts3b20) (PrimeCache.append pts3b24 pts3b28))) pts3b32)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias3 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts3)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw3 : Layer 19 3 := PrimeCompact.restore pts3 bias3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b0 : Batch (raw3.data) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b2 : Batch (raw3.data) 2 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b4 : Batch (raw3.data) 4 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

end AP3361.Q19Powers

import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q19PowersPart2

namespace AP3361.Q19Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b6 : Batch (raw3.data) 6 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b8 : Batch (raw3.data) 8 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b10 : Batch (raw3.data) 10 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b12 : Batch (raw3.data) 12 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b14 : Batch (raw3.data) 14 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b16 : Batch (raw3.data) 16 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols3 : Table (raw3.data) 0 18 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols3b0 cols3b2) (PrimeCache.append cols3b4 cols3b6)) (PrimeCache.append (PrimeCache.append cols3b8 cols3b10) (PrimeCache.append cols3b12 cols3b14))) cols3b16)

noncomputable def layer3 : Layer 19 3 := PrimeCache.cache raw3 cols3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b0 : Batch (PrimeCompact.node allowed layer2 layer2) 0 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b4 : Batch (PrimeCompact.node allowed layer2 layer2) 4 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b8 : Batch (PrimeCompact.node allowed layer2 layer2) 8 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b12 : Batch (PrimeCompact.node allowed layer2 layer2) 12 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b16 : Batch (PrimeCompact.node allowed layer2 layer2) 16 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b20 : Batch (PrimeCompact.node allowed layer2 layer2) 20 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b24 : Batch (PrimeCompact.node allowed layer2 layer2) 24 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b28 : Batch (PrimeCompact.node allowed layer2 layer2) 28 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b32 : Batch (PrimeCompact.node allowed layer2 layer2) 32 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts4 : Batch (PrimeCompact.node allowed layer2 layer2) 0 35 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts4b0 pts4b4) (PrimeCache.append pts4b8 pts4b12)) (PrimeCache.append (PrimeCache.append pts4b16 pts4b20) (PrimeCache.append pts4b24 pts4b28))) pts4b32)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias4 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts4)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw4 : Layer 19 4 := PrimeCompact.restore pts4 bias4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b0 : Batch (raw4.data) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b2 : Batch (raw4.data) 2 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b4 : Batch (raw4.data) 4 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b6 : Batch (raw4.data) 6 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b8 : Batch (raw4.data) 8 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b10 : Batch (raw4.data) 10 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b12 : Batch (raw4.data) 12 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b14 : Batch (raw4.data) 14 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b16 : Batch (raw4.data) 16 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols4 : Table (raw4.data) 0 18 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols4b0 cols4b2) (PrimeCache.append cols4b4 cols4b6)) (PrimeCache.append (PrimeCache.append cols4b8 cols4b10) (PrimeCache.append cols4b12 cols4b14))) cols4b16)

noncomputable def layer4 : Layer 19 4 := PrimeCache.cache raw4 cols4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b0 : Batch (PrimeCompact.node allowed layer2 layer3) 0 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b4 : Batch (PrimeCompact.node allowed layer2 layer3) 4 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

end AP3361.Q19Powers

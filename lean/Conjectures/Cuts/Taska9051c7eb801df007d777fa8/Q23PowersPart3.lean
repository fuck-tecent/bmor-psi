import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q23PowersPart2

namespace AP3361.Q23Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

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
noncomputable def pts3b32 : Batch (PrimeCompact.node allowed layer1 layer2) 32 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b36 : Batch (PrimeCompact.node allowed layer1 layer2) 36 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b40 : Batch (PrimeCompact.node allowed layer1 layer2) 40 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts3 : Batch (PrimeCompact.node allowed layer1 layer2) 0 43 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts3b0 pts3b4) (PrimeCache.append pts3b8 pts3b12)) (PrimeCache.append (PrimeCache.append pts3b16 pts3b20) (PrimeCache.append pts3b24 pts3b28))) (PrimeCache.append (PrimeCache.append pts3b32 pts3b36) pts3b40))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias3 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts3)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw3 : Layer 23 3 := PrimeCompact.restore pts3 bias3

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b18 : Batch (raw3.data) 18 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b20 : Batch (raw3.data) 20 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols3 : Table (raw3.data) 0 22 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols3b0 cols3b2) (PrimeCache.append cols3b4 cols3b6)) (PrimeCache.append (PrimeCache.append cols3b8 cols3b10) (PrimeCache.append cols3b12 cols3b14))) (PrimeCache.append (PrimeCache.append cols3b16 cols3b18) cols3b20))

noncomputable def layer3 : Layer 23 3 := PrimeCache.cache raw3 cols3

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

end AP3361.Q23Powers

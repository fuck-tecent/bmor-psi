import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q43PowersPart2

namespace AP3361.Q43Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b40 : Batch (PrimeCompact.node allowed layer1 layer2) 40 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b44 : Batch (PrimeCompact.node allowed layer1 layer2) 44 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b48 : Batch (PrimeCompact.node allowed layer1 layer2) 48 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b52 : Batch (PrimeCompact.node allowed layer1 layer2) 52 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b56 : Batch (PrimeCompact.node allowed layer1 layer2) 56 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b60 : Batch (PrimeCompact.node allowed layer1 layer2) 60 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b64 : Batch (PrimeCompact.node allowed layer1 layer2) 64 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b68 : Batch (PrimeCompact.node allowed layer1 layer2) 68 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b72 : Batch (PrimeCompact.node allowed layer1 layer2) 72 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b76 : Batch (PrimeCompact.node allowed layer1 layer2) 76 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b80 : Batch (PrimeCompact.node allowed layer1 layer2) 80 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts3 : Batch (PrimeCompact.node allowed layer1 layer2) 0 83 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts3b0 pts3b4) (PrimeCache.append pts3b8 pts3b12)) (PrimeCache.append (PrimeCache.append pts3b16 pts3b20) (PrimeCache.append pts3b24 pts3b28))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts3b32 pts3b36) (PrimeCache.append pts3b40 pts3b44)) (PrimeCache.append (PrimeCache.append pts3b48 pts3b52) (PrimeCache.append pts3b56 pts3b60)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts3b64 pts3b68) (PrimeCache.append pts3b72 pts3b76)) pts3b80))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias3 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts3)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw3 : Layer 43 3 := PrimeCompact.restore pts3 bias3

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b22 : Batch (raw3.data) 22 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b24 : Batch (raw3.data) 24 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b26 : Batch (raw3.data) 26 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b28 : Batch (raw3.data) 28 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b30 : Batch (raw3.data) 30 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b32 : Batch (raw3.data) 32 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b34 : Batch (raw3.data) 34 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b36 : Batch (raw3.data) 36 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b38 : Batch (raw3.data) 38 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols3b40 : Batch (raw3.data) 40 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols3 : Table (raw3.data) 0 42 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols3b0 cols3b2) (PrimeCache.append cols3b4 cols3b6)) (PrimeCache.append (PrimeCache.append cols3b8 cols3b10) (PrimeCache.append cols3b12 cols3b14))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols3b16 cols3b18) (PrimeCache.append cols3b20 cols3b22)) (PrimeCache.append (PrimeCache.append cols3b24 cols3b26) (PrimeCache.append cols3b28 cols3b30)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols3b32 cols3b34) (PrimeCache.append cols3b36 cols3b38)) cols3b40))

noncomputable def layer3 : Layer 43 3 := PrimeCache.cache raw3 cols3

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

end AP3361.Q43Powers

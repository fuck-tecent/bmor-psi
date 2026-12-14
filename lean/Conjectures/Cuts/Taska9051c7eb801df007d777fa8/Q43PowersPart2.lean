import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q43PowersPart1

namespace AP3361.Q43Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b64 : Batch (PrimeCompact.node allowed layer1 layer1) 64 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b68 : Batch (PrimeCompact.node allowed layer1 layer1) 68 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b72 : Batch (PrimeCompact.node allowed layer1 layer1) 72 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b76 : Batch (PrimeCompact.node allowed layer1 layer1) 76 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b80 : Batch (PrimeCompact.node allowed layer1 layer1) 80 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts2 : Batch (PrimeCompact.node allowed layer1 layer1) 0 83 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts2b0 pts2b4) (PrimeCache.append pts2b8 pts2b12)) (PrimeCache.append (PrimeCache.append pts2b16 pts2b20) (PrimeCache.append pts2b24 pts2b28))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts2b32 pts2b36) (PrimeCache.append pts2b40 pts2b44)) (PrimeCache.append (PrimeCache.append pts2b48 pts2b52) (PrimeCache.append pts2b56 pts2b60)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts2b64 pts2b68) (PrimeCache.append pts2b72 pts2b76)) pts2b80))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias2 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts2)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw2 : Layer 43 2 := PrimeCompact.restore pts2 bias2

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b18 : Batch (raw2.data) 18 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b20 : Batch (raw2.data) 20 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b22 : Batch (raw2.data) 22 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b24 : Batch (raw2.data) 24 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b26 : Batch (raw2.data) 26 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b28 : Batch (raw2.data) 28 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b30 : Batch (raw2.data) 30 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b32 : Batch (raw2.data) 32 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b34 : Batch (raw2.data) 34 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b36 : Batch (raw2.data) 36 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b38 : Batch (raw2.data) 38 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols2b40 : Batch (raw2.data) 40 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols2 : Table (raw2.data) 0 42 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols2b0 cols2b2) (PrimeCache.append cols2b4 cols2b6)) (PrimeCache.append (PrimeCache.append cols2b8 cols2b10) (PrimeCache.append cols2b12 cols2b14))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols2b16 cols2b18) (PrimeCache.append cols2b20 cols2b22)) (PrimeCache.append (PrimeCache.append cols2b24 cols2b26) (PrimeCache.append cols2b28 cols2b30)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols2b32 cols2b34) (PrimeCache.append cols2b36 cols2b38)) cols2b40))

noncomputable def layer2 : Layer 43 2 := PrimeCache.cache raw2 cols2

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
noncomputable def pts3b32 : Batch (PrimeCompact.node allowed layer1 layer2) 32 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts3b36 : Batch (PrimeCompact.node allowed layer1 layer2) 36 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

end AP3361.Q43Powers

import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q13PowersPart1

namespace AP3361.Q13Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b12 : Batch (PrimeCompact.node allowed layer1 layer1) 12 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b16 : Batch (PrimeCompact.node allowed layer1 layer1) 16 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b20 : Batch (PrimeCompact.node allowed layer1 layer1) 20 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts2 : Batch (PrimeCompact.node allowed layer1 layer1) 0 23 := (PrimeCache.append (PrimeCache.append (PrimeCache.append pts2b0 pts2b4) (PrimeCache.append pts2b8 pts2b12)) (PrimeCache.append pts2b16 pts2b20))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias2 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts2)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw2 : Layer 13 2 := PrimeCompact.restore pts2 bias2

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

noncomputable def cols2 : Table (raw2.data) 0 12 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols2b0 cols2b2) (PrimeCache.append cols2b4 cols2b6)) (PrimeCache.append cols2b8 cols2b10))

noncomputable def layer2 : Layer 13 2 := PrimeCache.cache raw2 cols2

end AP3361.Q13Powers

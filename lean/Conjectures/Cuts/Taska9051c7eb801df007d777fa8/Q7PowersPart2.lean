import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q7PowersPart1

namespace AP3361.Q7Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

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
noncomputable def pts3b8 : Batch (PrimeCompact.node allowed layer1 layer2) 8 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts3 : Batch (PrimeCompact.node allowed layer1 layer2) 0 11 := (PrimeCache.append (PrimeCache.append pts3b0 pts3b4) pts3b8)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias3 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts3)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw3 : Layer 7 3 := PrimeCompact.restore pts3 bias3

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

noncomputable def cols3 : Table (raw3.data) 0 6 := PrimeCache.table (PrimeCache.append (PrimeCache.append cols3b0 cols3b2) cols3b4)

noncomputable def layer3 : Layer 7 3 := PrimeCache.cache raw3 cols3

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
noncomputable def pts4b8 : Batch (PrimeCompact.node allowed layer2 layer2) 8 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts4 : Batch (PrimeCompact.node allowed layer2 layer2) 0 11 := (PrimeCache.append (PrimeCache.append pts4b0 pts4b4) pts4b8)

end AP3361.Q7Powers

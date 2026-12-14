import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11PowersPart3

namespace AP3361.Q11Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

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
noncomputable def pts4b16 : Batch (PrimeCompact.node allowed layer2 layer2) 16 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts4 : Batch (PrimeCompact.node allowed layer2 layer2) 0 19 := (PrimeCache.append (PrimeCache.append (PrimeCache.append pts4b0 pts4b4) (PrimeCache.append pts4b8 pts4b12)) pts4b16)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias4 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts4)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw4 : Layer 11 4 := PrimeCompact.restore pts4 bias4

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

noncomputable def cols4 : Table (raw4.data) 0 10 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols4b0 cols4b2) (PrimeCache.append cols4b4 cols4b6)) cols4b8)

noncomputable def layer4 : Layer 11 4 := PrimeCache.cache raw4 cols4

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b8 : Batch (PrimeCompact.node allowed layer2 layer3) 8 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b12 : Batch (PrimeCompact.node allowed layer2 layer3) 12 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

end AP3361.Q11Powers

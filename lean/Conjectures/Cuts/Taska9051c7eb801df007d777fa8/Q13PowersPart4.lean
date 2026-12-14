import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q13PowersPart3

namespace AP3361.Q13Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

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

noncomputable def cols3 : Table (raw3.data) 0 12 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols3b0 cols3b2) (PrimeCache.append cols3b4 cols3b6)) (PrimeCache.append cols3b8 cols3b10))

noncomputable def layer3 : Layer 13 3 := PrimeCache.cache raw3 cols3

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
noncomputable def pts4b20 : Batch (PrimeCompact.node allowed layer2 layer2) 20 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts4 : Batch (PrimeCompact.node allowed layer2 layer2) 0 23 := (PrimeCache.append (PrimeCache.append (PrimeCache.append pts4b0 pts4b4) (PrimeCache.append pts4b8 pts4b12)) (PrimeCache.append pts4b16 pts4b20))

end AP3361.Q13Powers

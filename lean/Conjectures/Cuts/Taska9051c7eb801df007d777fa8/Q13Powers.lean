import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q13PowersPart5

namespace AP3361.Q13Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b4 : Batch (raw5.data) 4 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b6 : Batch (raw5.data) 6 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b8 : Batch (raw5.data) 8 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b10 : Batch (raw5.data) 10 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols5 : Table (raw5.data) 0 12 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols5b0 cols5b2) (PrimeCache.append cols5b4 cols5b6)) (PrimeCache.append cols5b8 cols5b10))

noncomputable def layer5 : Layer 13 5 := PrimeCache.cache raw5 cols5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b0 : Batch (PrimeCompact.node allowed layer3 layer3) 0 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b4 : Batch (PrimeCompact.node allowed layer3 layer3) 4 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b8 : Batch (PrimeCompact.node allowed layer3 layer3) 8 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b12 : Batch (PrimeCompact.node allowed layer3 layer3) 12 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b16 : Batch (PrimeCompact.node allowed layer3 layer3) 16 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b20 : Batch (PrimeCompact.node allowed layer3 layer3) 20 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts6 : Batch (PrimeCompact.node allowed layer3 layer3) 0 23 := (PrimeCache.append (PrimeCache.append (PrimeCache.append pts6b0 pts6b4) (PrimeCache.append pts6b8 pts6b12)) (PrimeCache.append pts6b16 pts6b20))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias6 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts6)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw6 : Layer 13 6 := PrimeCompact.restore pts6 bias6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b0 : Batch (raw6.data) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b2 : Batch (raw6.data) 2 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b4 : Batch (raw6.data) 4 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b6 : Batch (raw6.data) 6 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b8 : Batch (raw6.data) 8 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b10 : Batch (raw6.data) 10 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols6 : Table (raw6.data) 0 12 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols6b0 cols6b2) (PrimeCache.append cols6b4 cols6b6)) (PrimeCache.append cols6b8 cols6b10))

noncomputable def layer6 : Layer 13 6 := PrimeCache.cache raw6 cols6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b0 : Batch (PrimeCompact.node allowed layer3 layer4) 0 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b4 : Batch (PrimeCompact.node allowed layer3 layer4) 4 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b8 : Batch (PrimeCompact.node allowed layer3 layer4) 8 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b12 : Batch (PrimeCompact.node allowed layer3 layer4) 12 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b16 : Batch (PrimeCompact.node allowed layer3 layer4) 16 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b20 : Batch (PrimeCompact.node allowed layer3 layer4) 20 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts7 : Batch (PrimeCompact.node allowed layer3 layer4) 0 23 := (PrimeCache.append (PrimeCache.append (PrimeCache.append pts7b0 pts7b4) (PrimeCache.append pts7b8 pts7b12)) (PrimeCache.append pts7b16 pts7b20))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias7 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts7)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw7 : Layer 13 7 := PrimeCompact.restore pts7 bias7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b0 : Batch (raw7.data) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b2 : Batch (raw7.data) 2 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b4 : Batch (raw7.data) 4 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b6 : Batch (raw7.data) 6 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b8 : Batch (raw7.data) 8 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b10 : Batch (raw7.data) 10 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols7 : Table (raw7.data) 0 12 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols7b0 cols7b2) (PrimeCache.append cols7b4 cols7b6)) (PrimeCache.append cols7b8 cols7b10))

noncomputable def layer7 : Layer 13 7 := PrimeCache.cache raw7 cols7

end AP3361.Q13Powers

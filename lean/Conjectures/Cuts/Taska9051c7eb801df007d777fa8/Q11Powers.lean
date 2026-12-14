import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11PowersPart4

namespace AP3361.Q11Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b16 : Batch (PrimeCompact.node allowed layer2 layer3) 16 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts5 : Batch (PrimeCompact.node allowed layer2 layer3) 0 19 := (PrimeCache.append (PrimeCache.append (PrimeCache.append pts5b0 pts5b4) (PrimeCache.append pts5b8 pts5b12)) pts5b16)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias5 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts5)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw5 : Layer 11 5 := PrimeCompact.restore pts5 bias5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b0 : Batch (raw5.data) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b2 : Batch (raw5.data) 2 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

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

noncomputable def cols5 : Table (raw5.data) 0 10 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols5b0 cols5b2) (PrimeCache.append cols5b4 cols5b6)) cols5b8)

noncomputable def layer5 : Layer 11 5 := PrimeCache.cache raw5 cols5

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
noncomputable def pts6b16 : Batch (PrimeCompact.node allowed layer3 layer3) 16 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts6 : Batch (PrimeCompact.node allowed layer3 layer3) 0 19 := (PrimeCache.append (PrimeCache.append (PrimeCache.append pts6b0 pts6b4) (PrimeCache.append pts6b8 pts6b12)) pts6b16)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias6 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts6)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw6 : Layer 11 6 := PrimeCompact.restore pts6 bias6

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

noncomputable def cols6 : Table (raw6.data) 0 10 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols6b0 cols6b2) (PrimeCache.append cols6b4 cols6b6)) cols6b8)

noncomputable def layer6 : Layer 11 6 := PrimeCache.cache raw6 cols6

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
noncomputable def pts7b16 : Batch (PrimeCompact.node allowed layer3 layer4) 16 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts7 : Batch (PrimeCompact.node allowed layer3 layer4) 0 19 := (PrimeCache.append (PrimeCache.append (PrimeCache.append pts7b0 pts7b4) (PrimeCache.append pts7b8 pts7b12)) pts7b16)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias7 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts7)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw7 : Layer 11 7 := PrimeCompact.restore pts7 bias7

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

noncomputable def cols7 : Table (raw7.data) 0 10 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols7b0 cols7b2) (PrimeCache.append cols7b4 cols7b6)) cols7b8)

noncomputable def layer7 : Layer 11 7 := PrimeCache.cache raw7 cols7

end AP3361.Q11Powers

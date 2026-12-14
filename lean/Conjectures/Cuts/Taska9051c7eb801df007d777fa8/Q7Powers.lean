import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q7PowersPart2

namespace AP3361.Q7Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias4 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts4)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw4 : Layer 7 4 := PrimeCompact.restore pts4 bias4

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

noncomputable def cols4 : Table (raw4.data) 0 6 := PrimeCache.table (PrimeCache.append (PrimeCache.append cols4b0 cols4b2) cols4b4)

noncomputable def layer4 : Layer 7 4 := PrimeCache.cache raw4 cols4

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
noncomputable def pts5b8 : Batch (PrimeCompact.node allowed layer2 layer3) 8 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts5 : Batch (PrimeCompact.node allowed layer2 layer3) 0 11 := (PrimeCache.append (PrimeCache.append pts5b0 pts5b4) pts5b8)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias5 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts5)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw5 : Layer 7 5 := PrimeCompact.restore pts5 bias5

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

noncomputable def cols5 : Table (raw5.data) 0 6 := PrimeCache.table (PrimeCache.append (PrimeCache.append cols5b0 cols5b2) cols5b4)

noncomputable def layer5 : Layer 7 5 := PrimeCache.cache raw5 cols5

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
noncomputable def pts6b8 : Batch (PrimeCompact.node allowed layer3 layer3) 8 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts6 : Batch (PrimeCompact.node allowed layer3 layer3) 0 11 := (PrimeCache.append (PrimeCache.append pts6b0 pts6b4) pts6b8)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias6 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts6)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw6 : Layer 7 6 := PrimeCompact.restore pts6 bias6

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

noncomputable def cols6 : Table (raw6.data) 0 6 := PrimeCache.table (PrimeCache.append (PrimeCache.append cols6b0 cols6b2) cols6b4)

noncomputable def layer6 : Layer 7 6 := PrimeCache.cache raw6 cols6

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
noncomputable def pts7b8 : Batch (PrimeCompact.node allowed layer3 layer4) 8 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts7 : Batch (PrimeCompact.node allowed layer3 layer4) 0 11 := (PrimeCache.append (PrimeCache.append pts7b0 pts7b4) pts7b8)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias7 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts7)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw7 : Layer 7 7 := PrimeCompact.restore pts7 bias7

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

noncomputable def cols7 : Table (raw7.data) 0 6 := PrimeCache.table (PrimeCache.append (PrimeCache.append cols7b0 cols7b2) cols7b4)

noncomputable def layer7 : Layer 7 7 := PrimeCache.cache raw7 cols7

end AP3361.Q7Powers

import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q23PowersPart4

namespace AP3361.Q23Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b32 : Batch (PrimeCompact.node allowed layer2 layer3) 32 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b36 : Batch (PrimeCompact.node allowed layer2 layer3) 36 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b40 : Batch (PrimeCompact.node allowed layer2 layer3) 40 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts5 : Batch (PrimeCompact.node allowed layer2 layer3) 0 43 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts5b0 pts5b4) (PrimeCache.append pts5b8 pts5b12)) (PrimeCache.append (PrimeCache.append pts5b16 pts5b20) (PrimeCache.append pts5b24 pts5b28))) (PrimeCache.append (PrimeCache.append pts5b32 pts5b36) pts5b40))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias5 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts5)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw5 : Layer 23 5 := PrimeCompact.restore pts5 bias5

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b10 : Batch (raw5.data) 10 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b12 : Batch (raw5.data) 12 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b14 : Batch (raw5.data) 14 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b16 : Batch (raw5.data) 16 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b18 : Batch (raw5.data) 18 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b20 : Batch (raw5.data) 20 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols5 : Table (raw5.data) 0 22 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols5b0 cols5b2) (PrimeCache.append cols5b4 cols5b6)) (PrimeCache.append (PrimeCache.append cols5b8 cols5b10) (PrimeCache.append cols5b12 cols5b14))) (PrimeCache.append (PrimeCache.append cols5b16 cols5b18) cols5b20))

noncomputable def layer5 : Layer 23 5 := PrimeCache.cache raw5 cols5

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
noncomputable def pts6b20 : Batch (PrimeCompact.node allowed layer3 layer3) 20 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b24 : Batch (PrimeCompact.node allowed layer3 layer3) 24 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b28 : Batch (PrimeCompact.node allowed layer3 layer3) 28 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b32 : Batch (PrimeCompact.node allowed layer3 layer3) 32 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b36 : Batch (PrimeCompact.node allowed layer3 layer3) 36 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b40 : Batch (PrimeCompact.node allowed layer3 layer3) 40 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts6 : Batch (PrimeCompact.node allowed layer3 layer3) 0 43 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts6b0 pts6b4) (PrimeCache.append pts6b8 pts6b12)) (PrimeCache.append (PrimeCache.append pts6b16 pts6b20) (PrimeCache.append pts6b24 pts6b28))) (PrimeCache.append (PrimeCache.append pts6b32 pts6b36) pts6b40))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias6 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts6)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw6 : Layer 23 6 := PrimeCompact.restore pts6 bias6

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b12 : Batch (raw6.data) 12 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b14 : Batch (raw6.data) 14 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b16 : Batch (raw6.data) 16 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b18 : Batch (raw6.data) 18 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b20 : Batch (raw6.data) 20 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols6 : Table (raw6.data) 0 22 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols6b0 cols6b2) (PrimeCache.append cols6b4 cols6b6)) (PrimeCache.append (PrimeCache.append cols6b8 cols6b10) (PrimeCache.append cols6b12 cols6b14))) (PrimeCache.append (PrimeCache.append cols6b16 cols6b18) cols6b20))

noncomputable def layer6 : Layer 23 6 := PrimeCache.cache raw6 cols6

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
noncomputable def pts7b20 : Batch (PrimeCompact.node allowed layer3 layer4) 20 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b24 : Batch (PrimeCompact.node allowed layer3 layer4) 24 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b28 : Batch (PrimeCompact.node allowed layer3 layer4) 28 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b32 : Batch (PrimeCompact.node allowed layer3 layer4) 32 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b36 : Batch (PrimeCompact.node allowed layer3 layer4) 36 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b40 : Batch (PrimeCompact.node allowed layer3 layer4) 40 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts7 : Batch (PrimeCompact.node allowed layer3 layer4) 0 43 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts7b0 pts7b4) (PrimeCache.append pts7b8 pts7b12)) (PrimeCache.append (PrimeCache.append pts7b16 pts7b20) (PrimeCache.append pts7b24 pts7b28))) (PrimeCache.append (PrimeCache.append pts7b32 pts7b36) pts7b40))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias7 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts7)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw7 : Layer 23 7 := PrimeCompact.restore pts7 bias7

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b12 : Batch (raw7.data) 12 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b14 : Batch (raw7.data) 14 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b16 : Batch (raw7.data) 16 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b18 : Batch (raw7.data) 18 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b20 : Batch (raw7.data) 20 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols7 : Table (raw7.data) 0 22 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols7b0 cols7b2) (PrimeCache.append cols7b4 cols7b6)) (PrimeCache.append (PrimeCache.append cols7b8 cols7b10) (PrimeCache.append cols7b12 cols7b14))) (PrimeCache.append (PrimeCache.append cols7b16 cols7b18) cols7b20))

noncomputable def layer7 : Layer 23 7 := PrimeCache.cache raw7 cols7

end AP3361.Q23Powers

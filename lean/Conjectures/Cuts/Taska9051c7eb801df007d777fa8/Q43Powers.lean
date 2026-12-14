import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q43PowersPart4

namespace AP3361.Q43Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b64 : Batch (PrimeCompact.node allowed layer2 layer3) 64 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b68 : Batch (PrimeCompact.node allowed layer2 layer3) 68 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b72 : Batch (PrimeCompact.node allowed layer2 layer3) 72 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b76 : Batch (PrimeCompact.node allowed layer2 layer3) 76 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b80 : Batch (PrimeCompact.node allowed layer2 layer3) 80 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts5 : Batch (PrimeCompact.node allowed layer2 layer3) 0 83 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts5b0 pts5b4) (PrimeCache.append pts5b8 pts5b12)) (PrimeCache.append (PrimeCache.append pts5b16 pts5b20) (PrimeCache.append pts5b24 pts5b28))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts5b32 pts5b36) (PrimeCache.append pts5b40 pts5b44)) (PrimeCache.append (PrimeCache.append pts5b48 pts5b52) (PrimeCache.append pts5b56 pts5b60)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts5b64 pts5b68) (PrimeCache.append pts5b72 pts5b76)) pts5b80))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias5 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts5)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw5 : Layer 43 5 := PrimeCompact.restore pts5 bias5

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b22 : Batch (raw5.data) 22 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b24 : Batch (raw5.data) 24 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b26 : Batch (raw5.data) 26 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b28 : Batch (raw5.data) 28 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b30 : Batch (raw5.data) 30 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b32 : Batch (raw5.data) 32 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b34 : Batch (raw5.data) 34 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b36 : Batch (raw5.data) 36 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b38 : Batch (raw5.data) 38 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols5b40 : Batch (raw5.data) 40 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols5 : Table (raw5.data) 0 42 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols5b0 cols5b2) (PrimeCache.append cols5b4 cols5b6)) (PrimeCache.append (PrimeCache.append cols5b8 cols5b10) (PrimeCache.append cols5b12 cols5b14))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols5b16 cols5b18) (PrimeCache.append cols5b20 cols5b22)) (PrimeCache.append (PrimeCache.append cols5b24 cols5b26) (PrimeCache.append cols5b28 cols5b30)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols5b32 cols5b34) (PrimeCache.append cols5b36 cols5b38)) cols5b40))

noncomputable def layer5 : Layer 43 5 := PrimeCache.cache raw5 cols5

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
noncomputable def pts6b40 : Batch (PrimeCompact.node allowed layer3 layer3) 40 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b44 : Batch (PrimeCompact.node allowed layer3 layer3) 44 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b48 : Batch (PrimeCompact.node allowed layer3 layer3) 48 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b52 : Batch (PrimeCompact.node allowed layer3 layer3) 52 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b56 : Batch (PrimeCompact.node allowed layer3 layer3) 56 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b60 : Batch (PrimeCompact.node allowed layer3 layer3) 60 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b64 : Batch (PrimeCompact.node allowed layer3 layer3) 64 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b68 : Batch (PrimeCompact.node allowed layer3 layer3) 68 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b72 : Batch (PrimeCompact.node allowed layer3 layer3) 72 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b76 : Batch (PrimeCompact.node allowed layer3 layer3) 76 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts6b80 : Batch (PrimeCompact.node allowed layer3 layer3) 80 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts6 : Batch (PrimeCompact.node allowed layer3 layer3) 0 83 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts6b0 pts6b4) (PrimeCache.append pts6b8 pts6b12)) (PrimeCache.append (PrimeCache.append pts6b16 pts6b20) (PrimeCache.append pts6b24 pts6b28))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts6b32 pts6b36) (PrimeCache.append pts6b40 pts6b44)) (PrimeCache.append (PrimeCache.append pts6b48 pts6b52) (PrimeCache.append pts6b56 pts6b60)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts6b64 pts6b68) (PrimeCache.append pts6b72 pts6b76)) pts6b80))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias6 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts6)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw6 : Layer 43 6 := PrimeCompact.restore pts6 bias6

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b22 : Batch (raw6.data) 22 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b24 : Batch (raw6.data) 24 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b26 : Batch (raw6.data) 26 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b28 : Batch (raw6.data) 28 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b30 : Batch (raw6.data) 30 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b32 : Batch (raw6.data) 32 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b34 : Batch (raw6.data) 34 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b36 : Batch (raw6.data) 36 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b38 : Batch (raw6.data) 38 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols6b40 : Batch (raw6.data) 40 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols6 : Table (raw6.data) 0 42 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols6b0 cols6b2) (PrimeCache.append cols6b4 cols6b6)) (PrimeCache.append (PrimeCache.append cols6b8 cols6b10) (PrimeCache.append cols6b12 cols6b14))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols6b16 cols6b18) (PrimeCache.append cols6b20 cols6b22)) (PrimeCache.append (PrimeCache.append cols6b24 cols6b26) (PrimeCache.append cols6b28 cols6b30)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols6b32 cols6b34) (PrimeCache.append cols6b36 cols6b38)) cols6b40))

noncomputable def layer6 : Layer 43 6 := PrimeCache.cache raw6 cols6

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
noncomputable def pts7b40 : Batch (PrimeCompact.node allowed layer3 layer4) 40 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b44 : Batch (PrimeCompact.node allowed layer3 layer4) 44 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b48 : Batch (PrimeCompact.node allowed layer3 layer4) 48 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b52 : Batch (PrimeCompact.node allowed layer3 layer4) 52 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b56 : Batch (PrimeCompact.node allowed layer3 layer4) 56 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b60 : Batch (PrimeCompact.node allowed layer3 layer4) 60 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b64 : Batch (PrimeCompact.node allowed layer3 layer4) 64 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b68 : Batch (PrimeCompact.node allowed layer3 layer4) 68 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b72 : Batch (PrimeCompact.node allowed layer3 layer4) 72 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b76 : Batch (PrimeCompact.node allowed layer3 layer4) 76 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts7b80 : Batch (PrimeCompact.node allowed layer3 layer4) 80 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts7 : Batch (PrimeCompact.node allowed layer3 layer4) 0 83 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts7b0 pts7b4) (PrimeCache.append pts7b8 pts7b12)) (PrimeCache.append (PrimeCache.append pts7b16 pts7b20) (PrimeCache.append pts7b24 pts7b28))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts7b32 pts7b36) (PrimeCache.append pts7b40 pts7b44)) (PrimeCache.append (PrimeCache.append pts7b48 pts7b52) (PrimeCache.append pts7b56 pts7b60)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts7b64 pts7b68) (PrimeCache.append pts7b72 pts7b76)) pts7b80))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias7 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts7)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw7 : Layer 43 7 := PrimeCompact.restore pts7 bias7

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b22 : Batch (raw7.data) 22 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b24 : Batch (raw7.data) 24 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b26 : Batch (raw7.data) 26 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b28 : Batch (raw7.data) 28 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b30 : Batch (raw7.data) 30 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b32 : Batch (raw7.data) 32 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b34 : Batch (raw7.data) 34 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b36 : Batch (raw7.data) 36 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b38 : Batch (raw7.data) 38 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols7b40 : Batch (raw7.data) 40 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols7 : Table (raw7.data) 0 42 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols7b0 cols7b2) (PrimeCache.append cols7b4 cols7b6)) (PrimeCache.append (PrimeCache.append cols7b8 cols7b10) (PrimeCache.append cols7b12 cols7b14))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols7b16 cols7b18) (PrimeCache.append cols7b20 cols7b22)) (PrimeCache.append (PrimeCache.append cols7b24 cols7b26) (PrimeCache.append cols7b28 cols7b30)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols7b32 cols7b34) (PrimeCache.append cols7b36 cols7b38)) cols7b40))

noncomputable def layer7 : Layer 43 7 := PrimeCache.cache raw7 cols7

end AP3361.Q43Powers

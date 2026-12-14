import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q47PowersPart4

namespace AP3361.Q47Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b84 : Batch (PrimeCompact.node allowed layer2 layer2) 84 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts4b88 : Batch (PrimeCompact.node allowed layer2 layer2) 88 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts4 : Batch (PrimeCompact.node allowed layer2 layer2) 0 91 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts4b0 pts4b4) (PrimeCache.append pts4b8 pts4b12)) (PrimeCache.append (PrimeCache.append pts4b16 pts4b20) (PrimeCache.append pts4b24 pts4b28))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts4b32 pts4b36) (PrimeCache.append pts4b40 pts4b44)) (PrimeCache.append (PrimeCache.append pts4b48 pts4b52) (PrimeCache.append pts4b56 pts4b60)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts4b64 pts4b68) (PrimeCache.append pts4b72 pts4b76)) (PrimeCache.append (PrimeCache.append pts4b80 pts4b84) pts4b88)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias4 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts4)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw4 : Layer 47 4 := PrimeCompact.restore pts4 bias4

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b10 : Batch (raw4.data) 10 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b12 : Batch (raw4.data) 12 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b14 : Batch (raw4.data) 14 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b16 : Batch (raw4.data) 16 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b18 : Batch (raw4.data) 18 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b20 : Batch (raw4.data) 20 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b22 : Batch (raw4.data) 22 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b24 : Batch (raw4.data) 24 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b26 : Batch (raw4.data) 26 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b28 : Batch (raw4.data) 28 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b30 : Batch (raw4.data) 30 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b32 : Batch (raw4.data) 32 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b34 : Batch (raw4.data) 34 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b36 : Batch (raw4.data) 36 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b38 : Batch (raw4.data) 38 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b40 : Batch (raw4.data) 40 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b42 : Batch (raw4.data) 42 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols4b44 : Batch (raw4.data) 44 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols4 : Table (raw4.data) 0 46 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols4b0 cols4b2) (PrimeCache.append cols4b4 cols4b6)) (PrimeCache.append (PrimeCache.append cols4b8 cols4b10) (PrimeCache.append cols4b12 cols4b14))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols4b16 cols4b18) (PrimeCache.append cols4b20 cols4b22)) (PrimeCache.append (PrimeCache.append cols4b24 cols4b26) (PrimeCache.append cols4b28 cols4b30)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append cols4b32 cols4b34) (PrimeCache.append cols4b36 cols4b38)) (PrimeCache.append (PrimeCache.append cols4b40 cols4b42) cols4b44)))

noncomputable def layer4 : Layer 47 4 := PrimeCache.cache raw4 cols4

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b16 : Batch (PrimeCompact.node allowed layer2 layer3) 16 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b20 : Batch (PrimeCompact.node allowed layer2 layer3) 20 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b24 : Batch (PrimeCompact.node allowed layer2 layer3) 24 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b28 : Batch (PrimeCompact.node allowed layer2 layer3) 28 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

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
noncomputable def pts5b40 : Batch (PrimeCompact.node allowed layer2 layer3) 40 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b44 : Batch (PrimeCompact.node allowed layer2 layer3) 44 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b48 : Batch (PrimeCompact.node allowed layer2 layer3) 48 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b52 : Batch (PrimeCompact.node allowed layer2 layer3) 52 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b56 : Batch (PrimeCompact.node allowed layer2 layer3) 56 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b60 : Batch (PrimeCompact.node allowed layer2 layer3) 60 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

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
noncomputable def pts5b80 : Batch (PrimeCompact.node allowed layer2 layer3) 80 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b84 : Batch (PrimeCompact.node allowed layer2 layer3) 84 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts5b88 : Batch (PrimeCompact.node allowed layer2 layer3) 88 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts5 : Batch (PrimeCompact.node allowed layer2 layer3) 0 91 := (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append pts5b0 pts5b4) (PrimeCache.append pts5b8 pts5b12)) (PrimeCache.append (PrimeCache.append pts5b16 pts5b20) (PrimeCache.append pts5b24 pts5b28))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts5b32 pts5b36) (PrimeCache.append pts5b40 pts5b44)) (PrimeCache.append (PrimeCache.append pts5b48 pts5b52) (PrimeCache.append pts5b56 pts5b60)))) (PrimeCache.append (PrimeCache.append (PrimeCache.append pts5b64 pts5b68) (PrimeCache.append pts5b72 pts5b76)) (PrimeCache.append (PrimeCache.append pts5b80 pts5b84) pts5b88)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias5 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts5)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw5 : Layer 47 5 := PrimeCompact.restore pts5 bias5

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

end AP3361.Q47Powers

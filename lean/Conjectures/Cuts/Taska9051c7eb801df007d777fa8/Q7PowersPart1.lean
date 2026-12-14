import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q7Hist

namespace AP3361.Q7Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

theorem allowed : Allowed 7 := by decide

noncomputable def seed : Layer 7 1 := input allowed Q7Hist.root (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b0 : Batch (seed.data) 0 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b1 : Batch (seed.data) 1 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b2 : Batch (seed.data) 2 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b3 : Batch (seed.data) 3 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b4 : Batch (seed.data) 4 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b5 : Batch (seed.data) 5 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols1 : Table (seed.data) 0 6 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append cols1b0 cols1b1) (PrimeCache.append cols1b2 cols1b3)) (PrimeCache.append cols1b4 cols1b5))

noncomputable def layer1 : Layer 7 1 := PrimeCache.cache seed cols1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b0 : Batch (PrimeCompact.node allowed layer1 layer1) 0 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b4 : Batch (PrimeCompact.node allowed layer1 layer1) 4 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def pts2b8 : Batch (PrimeCompact.node allowed layer1 layer1) 8 3 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def pts2 : Batch (PrimeCompact.node allowed layer1 layer1) 0 11 := (PrimeCache.append (PrimeCache.append pts2b0 pts2b4) pts2b8)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bias2 : {v : ℕ // v = Nat.mul (PrimeCompact.common (PrimeCache.table pts2)) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def raw2 : Layer 7 2 := PrimeCompact.restore pts2 bias2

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

noncomputable def cols2 : Table (raw2.data) 0 6 := PrimeCache.table (PrimeCache.append (PrimeCache.append cols2b0 cols2b2) cols2b4)

noncomputable def layer2 : Layer 7 2 := PrimeCache.cache raw2 cols2

end AP3361.Q7Powers

import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q13Hist

namespace AP3361.Q13Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

theorem allowed : Allowed 13 := by decide

noncomputable def seed : Layer 13 1 := input allowed Q13Hist.root (by decide)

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b6 : Batch (seed.data) 6 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b7 : Batch (seed.data) 7 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b8 : Batch (seed.data) 8 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b9 : Batch (seed.data) 9 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b10 : Batch (seed.data) 10 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def cols1b11 : Batch (seed.data) 11 1 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def cols1 : Table (seed.data) 0 12 := PrimeCache.table (PrimeCache.append (PrimeCache.append (PrimeCache.append (PrimeCache.append cols1b0 cols1b1) (PrimeCache.append cols1b2 cols1b3)) (PrimeCache.append (PrimeCache.append cols1b4 cols1b5) (PrimeCache.append cols1b6 cols1b7))) (PrimeCache.append (PrimeCache.append cols1b8 cols1b9) (PrimeCache.append cols1b10 cols1b11)))

noncomputable def layer1 : Layer 13 1 := PrimeCache.cache seed cols1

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
noncomputable def pts2b8 : Batch (PrimeCompact.node allowed layer1 layer1) 8 4 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

end AP3361.Q13Powers

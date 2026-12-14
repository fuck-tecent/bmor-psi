import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q3Hist

namespace AP3361.Q3Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

theorem allowed : Allowed 3 := by decide

noncomputable def seed : Layer 3 1 := input allowed Q3Hist.root (by decide)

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

noncomputable def cols1 : Table (seed.data) 0 2 := PrimeCache.table (PrimeCache.append cols1b0 cols1b1)

noncomputable def layer1 : Layer 3 1 := PrimeCache.cache seed cols1

noncomputable def first : Paged 3 1 := Paged.ofLayer layer1

noncomputable def raw2 : Paged 3 2 := first.mul first allowed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb2x0b0 : Batch (component raw2 0) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb2x0 : Table (component raw2 0) 0 2 := PrimeCache.table limb2x0b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb2x1b0 : Batch (component raw2 1) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb2x1 : Table (component raw2 1) 0 2 := PrimeCache.table limb2x1b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb2x2b0 : Batch (component raw2 2) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb2x2 : Table (component raw2 2) 0 2 := PrimeCache.table limb2x2b0

noncomputable def layer2 : Paged 3 2 := cachePages raw2 limb2x0 limb2x1 limb2x2

noncomputable def raw3 : Paged 3 3 := first.mul layer2 allowed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb3x0b0 : Batch (component raw3 0) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb3x0 : Table (component raw3 0) 0 2 := PrimeCache.table limb3x0b0

end AP3361.Q3Powers

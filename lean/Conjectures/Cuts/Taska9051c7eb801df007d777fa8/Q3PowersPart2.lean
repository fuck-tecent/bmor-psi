import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q3PowersPart1

namespace AP3361.Q3Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb3x1b0 : Batch (component raw3 1) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb3x1 : Table (component raw3 1) 0 2 := PrimeCache.table limb3x1b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb3x2b0 : Batch (component raw3 2) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb3x2 : Table (component raw3 2) 0 2 := PrimeCache.table limb3x2b0

noncomputable def layer3 : Paged 3 3 := cachePages raw3 limb3x0 limb3x1 limb3x2

noncomputable def raw4 : Paged 3 4 := layer2.mul layer2 allowed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb4x0b0 : Batch (component raw4 0) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb4x0 : Table (component raw4 0) 0 2 := PrimeCache.table limb4x0b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb4x1b0 : Batch (component raw4 1) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb4x1 : Table (component raw4 1) 0 2 := PrimeCache.table limb4x1b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb4x2b0 : Batch (component raw4 2) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb4x2 : Table (component raw4 2) 0 2 := PrimeCache.table limb4x2b0

noncomputable def layer4 : Paged 3 4 := cachePages raw4 limb4x0 limb4x1 limb4x2

noncomputable def raw5 : Paged 3 5 := layer2.mul layer3 allowed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb5x0b0 : Batch (component raw5 0) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb5x0 : Table (component raw5 0) 0 2 := PrimeCache.table limb5x0b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb5x1b0 : Batch (component raw5 1) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb5x1 : Table (component raw5 1) 0 2 := PrimeCache.table limb5x1b0

end AP3361.Q3Powers

import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q3PowersPart2

namespace AP3361.Q3Powers
open PrimePowerAP.FastConvolution AP3361.PrimeCyclic AP3361.PrimeLayers
open AP3361.PrimePages AP3361.PrimeSpectra AP3361.PrimeCache

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb5x2b0 : Batch (component raw5 2) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb5x2 : Table (component raw5 2) 0 2 := PrimeCache.table limb5x2b0

noncomputable def layer5 : Paged 3 5 := cachePages raw5 limb5x0 limb5x1 limb5x2

noncomputable def raw6 : Paged 3 6 := layer3.mul layer3 allowed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb6x0b0 : Batch (component raw6 0) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb6x0 : Table (component raw6 0) 0 2 := PrimeCache.table limb6x0b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb6x1b0 : Batch (component raw6 1) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb6x1 : Table (component raw6 1) 0 2 := PrimeCache.table limb6x1b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb6x2b0 : Batch (component raw6 2) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb6x2 : Table (component raw6 2) 0 2 := PrimeCache.table limb6x2b0

noncomputable def layer6 : Paged 3 6 := cachePages raw6 limb6x0 limb6x1 limb6x2

noncomputable def raw7 : Paged 3 7 := layer3.mul layer4 allowed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb7x0b0 : Batch (component raw7 0) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb7x0 : Table (component raw7 0) 0 2 := PrimeCache.table limb7x0b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb7x1b0 : Batch (component raw7 1) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb7x1 : Table (component raw7 1) 0 2 := PrimeCache.table limb7x1b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def limb7x2b0 : Batch (component raw7 2) 0 2 := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def limb7x2 : Table (component raw7 2) 0 2 := PrimeCache.table limb7x2b0

noncomputable def layer7 : Paged 3 7 := cachePages raw7 limb7x0 limb7x1 limb7x2

end AP3361.Q3Powers

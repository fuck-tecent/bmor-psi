import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources14
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources20
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources30
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources8

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P2S1K6False :=
  binFromAdjacent9 savedRow9_6 (referenceScalar9 ⟨5,by decide⟩) (by decide) 1 0 2 0 1 262131 false (by decide) (by decide) (by decide) binMoment9C1P0S0K6False (savedNatural (adjacentSample9 savedRow9_6 1 2 1 (refinedLayout9.firstBin 0 0+4*262131) 262131 false binMoment9C1P0S0K6False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P2S1K6True :=
  binFromAdjacent9 savedRow9_6 (referenceScalar9 ⟨5,by decide⟩) (by decide) 1 0 2 0 1 262131 true (by decide) (by decide) (by decide) binMoment9C1P0S0K6True (savedNatural (adjacentSample9 savedRow9_6 1 2 1 (refinedLayout9.firstBin 0 0+4*262131) 262131 true binMoment9C1P0S0K6True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C1P0S0Details
end SourceBinMomentCase9C1P0S0Details
open SourceBinMomentCase9C1P0S0Details

private noncomputable def SourceBinMomentCase9C1P0S0Details.binValues9C1P0S0 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C1P0S0K1False.val
  | ⟨0,_⟩,true => binMoment9C1P0S0K1True.val
  | ⟨1,_⟩,false => binMoment9C1P0S0K2False.val
  | ⟨1,_⟩,true => binMoment9C1P0S0K2True.val
  | ⟨2,_⟩,false => binMoment9C1P0S0K3False.val
  | ⟨2,_⟩,true => binMoment9C1P0S0K3True.val
  | ⟨3,_⟩,false => binMoment9C1P0S0K4False.val
  | ⟨3,_⟩,true => binMoment9C1P0S0K4True.val
  | ⟨4,_⟩,false => binMoment9C1P0S0K5False.val
  | ⟨4,_⟩,true => binMoment9C1P0S0K5True.val
  | ⟨5,_⟩,false => binMoment9C1P0S0K6False.val
  | ⟨5,_⟩,true => binMoment9C1P0S0K6True.val
  | ⟨6,_⟩,false => binMoment9C1P0S0K7False.val
  | ⟨6,_⟩,true => binMoment9C1P0S0K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C1P0S0Details.agrees (m : Fin 7) (v : Bool) : binValues9C1P0S0 m v=binSample9 (verifiedFamily9.rows m) 1 0 0 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C1P0S0K1False.property
  | ⟨0,_⟩,true => exact binMoment9C1P0S0K1True.property
  | ⟨1,_⟩,false => exact binMoment9C1P0S0K2False.property
  | ⟨1,_⟩,true => exact binMoment9C1P0S0K2True.property
  | ⟨2,_⟩,false => exact binMoment9C1P0S0K3False.property
  | ⟨2,_⟩,true => exact binMoment9C1P0S0K3True.property
  | ⟨3,_⟩,false => exact binMoment9C1P0S0K4False.property
  | ⟨3,_⟩,true => exact binMoment9C1P0S0K4True.property
  | ⟨4,_⟩,false => exact binMoment9C1P0S0K5False.property
  | ⟨4,_⟩,true => exact binMoment9C1P0S0K5True.property
  | ⟨5,_⟩,false => exact binMoment9C1P0S0K6False.property
  | ⟨5,_⟩,true => exact binMoment9C1P0S0K6True.property
  | ⟨6,_⟩,false => exact binMoment9C1P0S0K7False.property
  | ⟨6,_⟩,true => exact binMoment9C1P0S0K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C1P0S0 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 1) 0 0 u := by
  apply binCheckOfSamples9 verifiedFamily9 1 0 0 u (binWindowTarget9P0S0 u) binValues9C1P0S0 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T0 := savedNatural (cyclotomicPoint49D5 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T1 := savedNatural (cyclotomicPoint49D5 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T2 := savedNatural (cyclotomicPoint49D5 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T12 := savedNatural (cyclotomicPoint49D5 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T13 := savedNatural (cyclotomicPoint49D5 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T14 := savedNatural (cyclotomicPoint49D5 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T15 := savedNatural (cyclotomicPoint49D5 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T16 := savedNatural (cyclotomicPoint49D5 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T17 := savedNatural (cyclotomicPoint49D5 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T18 := savedNatural (cyclotomicPoint49D5 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T19 := savedNatural (cyclotomicPoint49D5 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T20 := savedNatural (cyclotomicPoint49D5 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T27 := savedNatural (cyclotomicPoint49D5 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T28 := savedNatural (cyclotomicPoint49D5 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T29 := savedNatural (cyclotomicPoint49D5 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T3 := savedNatural (cyclotomicPoint49D5 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T4 := savedNatural (cyclotomicPoint49D5 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T5 := savedNatural (cyclotomicPoint49D5 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T30 := savedNatural (cyclotomicPoint49D5 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T31 := savedNatural (cyclotomicPoint49D5 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T32 := savedNatural (cyclotomicPoint49D5 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T33 := savedNatural (cyclotomicPoint49D5 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T34 := savedNatural (cyclotomicPoint49D5 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T35 := savedNatural (cyclotomicPoint49D5 35)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T42 := savedNatural (cyclotomicPoint49D5 42)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T43 := savedNatural (cyclotomicPoint49D5 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T44 := savedNatural (cyclotomicPoint49D5 44)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T51 := savedNatural (cyclotomicPoint49D5 51)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T52 := savedNatural (cyclotomicPoint49D5 52)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T53 := savedNatural (cyclotomicPoint49D5 53)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T60 := savedNatural (cyclotomicPoint49D5 60)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T61 := savedNatural (cyclotomicPoint49D5 61)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T62 := savedNatural (cyclotomicPoint49D5 62)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T72 := savedNatural (cyclotomicPoint49D5 72)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T73 := savedNatural (cyclotomicPoint49D5 73)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T74 := savedNatural (cyclotomicPoint49D5 74)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T9 := savedNatural (cyclotomicPoint49D5 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T10 := savedNatural (cyclotomicPoint49D5 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D5T11 := savedNatural (cyclotomicPoint49D5 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T0 := savedNatural (cyclotomicPoint49D6 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T1 := savedNatural (cyclotomicPoint49D6 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T2 := savedNatural (cyclotomicPoint49D6 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T30 := savedNatural (cyclotomicPoint49D6 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T31 := savedNatural (cyclotomicPoint49D6 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T32 := savedNatural (cyclotomicPoint49D6 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T39 := savedNatural (cyclotomicPoint49D6 39)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T40 := savedNatural (cyclotomicPoint49D6 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T41 := savedNatural (cyclotomicPoint49D6 41)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T48 := savedNatural (cyclotomicPoint49D6 48)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T49 := savedNatural (cyclotomicPoint49D6 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T50 := savedNatural (cyclotomicPoint49D6 50)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T57 := savedNatural (cyclotomicPoint49D6 57)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T58 := savedNatural (cyclotomicPoint49D6 58)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T59 := savedNatural (cyclotomicPoint49D6 59)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T60 := savedNatural (cyclotomicPoint49D6 60)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T61 := savedNatural (cyclotomicPoint49D6 61)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T62 := savedNatural (cyclotomicPoint49D6 62)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T66 := savedNatural (cyclotomicPoint49D6 66)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T67 := savedNatural (cyclotomicPoint49D6 67)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T68 := savedNatural (cyclotomicPoint49D6 68)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T69 := savedNatural (cyclotomicPoint49D6 69)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T70 := savedNatural (cyclotomicPoint49D6 70)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T71 := savedNatural (cyclotomicPoint49D6 71)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T75 := savedNatural (cyclotomicPoint49D6 75)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T9 := savedNatural (cyclotomicPoint49D6 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T10 := savedNatural (cyclotomicPoint49D6 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D6T11 := savedNatural (cyclotomicPoint49D6 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T0 := savedNatural (cyclotomicPoint49D7 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T1 := savedNatural (cyclotomicPoint49D7 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T2 := savedNatural (cyclotomicPoint49D7 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T15 := savedNatural (cyclotomicPoint49D7 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T16 := savedNatural (cyclotomicPoint49D7 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T17 := savedNatural (cyclotomicPoint49D7 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T18 := savedNatural (cyclotomicPoint49D7 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T19 := savedNatural (cyclotomicPoint49D7 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T20 := savedNatural (cyclotomicPoint49D7 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T21 := savedNatural (cyclotomicPoint49D7 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T22 := savedNatural (cyclotomicPoint49D7 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T23 := savedNatural (cyclotomicPoint49D7 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T24 := savedNatural (cyclotomicPoint49D7 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T25 := savedNatural (cyclotomicPoint49D7 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T26 := savedNatural (cyclotomicPoint49D7 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T27 := savedNatural (cyclotomicPoint49D7 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T28 := savedNatural (cyclotomicPoint49D7 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T29 := savedNatural (cyclotomicPoint49D7 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T3 := savedNatural (cyclotomicPoint49D7 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T4 := savedNatural (cyclotomicPoint49D7 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T5 := savedNatural (cyclotomicPoint49D7 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T30 := savedNatural (cyclotomicPoint49D7 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T31 := savedNatural (cyclotomicPoint49D7 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T32 := savedNatural (cyclotomicPoint49D7 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T33 := savedNatural (cyclotomicPoint49D7 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T34 := savedNatural (cyclotomicPoint49D7 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T35 := savedNatural (cyclotomicPoint49D7 35)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T36 := savedNatural (cyclotomicPoint49D7 36)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T37 := savedNatural (cyclotomicPoint49D7 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T38 := savedNatural (cyclotomicPoint49D7 38)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T39 := savedNatural (cyclotomicPoint49D7 39)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T40 := savedNatural (cyclotomicPoint49D7 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T41 := savedNatural (cyclotomicPoint49D7 41)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T42 := savedNatural (cyclotomicPoint49D7 42)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T43 := savedNatural (cyclotomicPoint49D7 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T44 := savedNatural (cyclotomicPoint49D7 44)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T45 := savedNatural (cyclotomicPoint49D7 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T46 := savedNatural (cyclotomicPoint49D7 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T47 := savedNatural (cyclotomicPoint49D7 47)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T48 := savedNatural (cyclotomicPoint49D7 48)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T49 := savedNatural (cyclotomicPoint49D7 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T50 := savedNatural (cyclotomicPoint49D7 50)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T51 := savedNatural (cyclotomicPoint49D7 51)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T52 := savedNatural (cyclotomicPoint49D7 52)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T53 := savedNatural (cyclotomicPoint49D7 53)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T54 := savedNatural (cyclotomicPoint49D7 54)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T55 := savedNatural (cyclotomicPoint49D7 55)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T56 := savedNatural (cyclotomicPoint49D7 56)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T57 := savedNatural (cyclotomicPoint49D7 57)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T58 := savedNatural (cyclotomicPoint49D7 58)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T59 := savedNatural (cyclotomicPoint49D7 59)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T6 := savedNatural (cyclotomicPoint49D7 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T7 := savedNatural (cyclotomicPoint49D7 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T8 := savedNatural (cyclotomicPoint49D7 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T60 := savedNatural (cyclotomicPoint49D7 60)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T61 := savedNatural (cyclotomicPoint49D7 61)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T62 := savedNatural (cyclotomicPoint49D7 62)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T63 := savedNatural (cyclotomicPoint49D7 63)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T64 := savedNatural (cyclotomicPoint49D7 64)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T65 := savedNatural (cyclotomicPoint49D7 65)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T66 := savedNatural (cyclotomicPoint49D7 66)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T67 := savedNatural (cyclotomicPoint49D7 67)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T68 := savedNatural (cyclotomicPoint49D7 68)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T69 := savedNatural (cyclotomicPoint49D7 69)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T70 := savedNatural (cyclotomicPoint49D7 70)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T71 := savedNatural (cyclotomicPoint49D7 71)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T72 := savedNatural (cyclotomicPoint49D7 72)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T73 := savedNatural (cyclotomicPoint49D7 73)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T74 := savedNatural (cyclotomicPoint49D7 74)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T75 := savedNatural (cyclotomicPoint49D7 75)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T9 := savedNatural (cyclotomicPoint49D7 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T10 := savedNatural (cyclotomicPoint49D7 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue49D7T11 := savedNatural (cyclotomicPoint49D7 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples49D5 : ℕ → ℕ
  | 0 => cyclotomicValue49D5T0.val
  | 1 => cyclotomicValue49D5T1.val
  | 2 => cyclotomicValue49D5T2.val
  | 3 => cyclotomicValue49D5T3.val
  | 4 => cyclotomicValue49D5T4.val
  | 5 => cyclotomicValue49D5T5.val
  | 6 => cyclotomicValue49D5T6.val
  | 7 => cyclotomicValue49D5T7.val
  | 8 => cyclotomicValue49D5T8.val
  | 9 => cyclotomicValue49D5T9.val
  | 10 => cyclotomicValue49D5T10.val
  | 11 => cyclotomicValue49D5T11.val
  | 12 => cyclotomicValue49D5T12.val
  | 13 => cyclotomicValue49D5T13.val
  | 14 => cyclotomicValue49D5T14.val
  | 15 => cyclotomicValue49D5T15.val
  | 16 => cyclotomicValue49D5T16.val
  | 17 => cyclotomicValue49D5T17.val
  | 18 => cyclotomicValue49D5T18.val
  | 19 => cyclotomicValue49D5T19.val
  | 20 => cyclotomicValue49D5T20.val
  | 21 => cyclotomicValue49D5T21.val
  | 22 => cyclotomicValue49D5T22.val
  | 23 => cyclotomicValue49D5T23.val
  | 24 => cyclotomicValue49D5T24.val
  | 25 => cyclotomicValue49D5T25.val
  | 26 => cyclotomicValue49D5T26.val
  | 27 => cyclotomicValue49D5T27.val
  | 28 => cyclotomicValue49D5T28.val
  | 29 => cyclotomicValue49D5T29.val
  | 30 => cyclotomicValue49D5T30.val
  | 31 => cyclotomicValue49D5T31.val
  | 32 => cyclotomicValue49D5T32.val
  | 33 => cyclotomicValue49D5T33.val
  | 34 => cyclotomicValue49D5T34.val
  | 35 => cyclotomicValue49D5T35.val
  | 36 => cyclotomicValue49D5T36.val
  | 37 => cyclotomicValue49D5T37.val
  | 38 => cyclotomicValue49D5T38.val
  | 39 => cyclotomicValue49D5T39.val
  | 40 => cyclotomicValue49D5T40.val
  | 41 => cyclotomicValue49D5T41.val
  | 42 => cyclotomicValue49D5T42.val
  | 43 => cyclotomicValue49D5T43.val
  | 44 => cyclotomicValue49D5T44.val
  | 45 => cyclotomicValue49D5T45.val
  | 46 => cyclotomicValue49D5T46.val
  | 47 => cyclotomicValue49D5T47.val
  | 48 => cyclotomicValue49D5T48.val
  | 49 => cyclotomicValue49D5T49.val
  | 50 => cyclotomicValue49D5T50.val
  | 51 => cyclotomicValue49D5T51.val
  | 52 => cyclotomicValue49D5T52.val
  | 53 => cyclotomicValue49D5T53.val
  | 54 => cyclotomicValue49D5T54.val
  | 55 => cyclotomicValue49D5T55.val
  | 56 => cyclotomicValue49D5T56.val
  | 57 => cyclotomicValue49D5T57.val
  | 58 => cyclotomicValue49D5T58.val
  | 59 => cyclotomicValue49D5T59.val
  | 60 => cyclotomicValue49D5T60.val
  | 61 => cyclotomicValue49D5T61.val
  | 62 => cyclotomicValue49D5T62.val
  | 63 => cyclotomicValue49D5T63.val
  | 64 => cyclotomicValue49D5T64.val
  | 65 => cyclotomicValue49D5T65.val
  | 66 => cyclotomicValue49D5T66.val
  | 67 => cyclotomicValue49D5T67.val
  | 68 => cyclotomicValue49D5T68.val
  | 69 => cyclotomicValue49D5T69.val
  | 70 => cyclotomicValue49D5T70.val
  | 71 => cyclotomicValue49D5T71.val
  | 72 => cyclotomicValue49D5T72.val
  | 73 => cyclotomicValue49D5T73.val
  | 74 => cyclotomicValue49D5T74.val
  | 75 => cyclotomicValue49D5T75.val
  | _ => 0

private theorem storedPoints49D5 : ∀ t : Fin 76, cyclotomicSamples49D5 t.val = cyclotomicPoint49D5 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue49D5T0.property
    | ⟨1, _⟩ => cyclotomicValue49D5T1.property
    | ⟨2, _⟩ => cyclotomicValue49D5T2.property
    | ⟨3, _⟩ => cyclotomicValue49D5T3.property
    | ⟨4, _⟩ => cyclotomicValue49D5T4.property
    | ⟨5, _⟩ => cyclotomicValue49D5T5.property
    | ⟨6, _⟩ => cyclotomicValue49D5T6.property
    | ⟨7, _⟩ => cyclotomicValue49D5T7.property
    | ⟨8, _⟩ => cyclotomicValue49D5T8.property
    | ⟨9, _⟩ => cyclotomicValue49D5T9.property
    | ⟨10, _⟩ => cyclotomicValue49D5T10.property
    | ⟨11, _⟩ => cyclotomicValue49D5T11.property
    | ⟨12, _⟩ => cyclotomicValue49D5T12.property
    | ⟨13, _⟩ => cyclotomicValue49D5T13.property
    | ⟨14, _⟩ => cyclotomicValue49D5T14.property
    | ⟨15, _⟩ => cyclotomicValue49D5T15.property
    | ⟨16, _⟩ => cyclotomicValue49D5T16.property
    | ⟨17, _⟩ => cyclotomicValue49D5T17.property
    | ⟨18, _⟩ => cyclotomicValue49D5T18.property
    | ⟨19, _⟩ => cyclotomicValue49D5T19.property
    | ⟨20, _⟩ => cyclotomicValue49D5T20.property
    | ⟨21, _⟩ => cyclotomicValue49D5T21.property
    | ⟨22, _⟩ => cyclotomicValue49D5T22.property
    | ⟨23, _⟩ => cyclotomicValue49D5T23.property
    | ⟨24, _⟩ => cyclotomicValue49D5T24.property
    | ⟨25, _⟩ => cyclotomicValue49D5T25.property
    | ⟨26, _⟩ => cyclotomicValue49D5T26.property
    | ⟨27, _⟩ => cyclotomicValue49D5T27.property
    | ⟨28, _⟩ => cyclotomicValue49D5T28.property
    | ⟨29, _⟩ => cyclotomicValue49D5T29.property
    | ⟨30, _⟩ => cyclotomicValue49D5T30.property
    | ⟨31, _⟩ => cyclotomicValue49D5T31.property
    | ⟨32, _⟩ => cyclotomicValue49D5T32.property
    | ⟨33, _⟩ => cyclotomicValue49D5T33.property
    | ⟨34, _⟩ => cyclotomicValue49D5T34.property
    | ⟨35, _⟩ => cyclotomicValue49D5T35.property
    | ⟨36, _⟩ => cyclotomicValue49D5T36.property
    | ⟨37, _⟩ => cyclotomicValue49D5T37.property
    | ⟨38, _⟩ => cyclotomicValue49D5T38.property
    | ⟨39, _⟩ => cyclotomicValue49D5T39.property
    | ⟨40, _⟩ => cyclotomicValue49D5T40.property
    | ⟨41, _⟩ => cyclotomicValue49D5T41.property
    | ⟨42, _⟩ => cyclotomicValue49D5T42.property
    | ⟨43, _⟩ => cyclotomicValue49D5T43.property
    | ⟨44, _⟩ => cyclotomicValue49D5T44.property
    | ⟨45, _⟩ => cyclotomicValue49D5T45.property
    | ⟨46, _⟩ => cyclotomicValue49D5T46.property
    | ⟨47, _⟩ => cyclotomicValue49D5T47.property
    | ⟨48, _⟩ => cyclotomicValue49D5T48.property
    | ⟨49, _⟩ => cyclotomicValue49D5T49.property
    | ⟨50, _⟩ => cyclotomicValue49D5T50.property
    | ⟨51, _⟩ => cyclotomicValue49D5T51.property
    | ⟨52, _⟩ => cyclotomicValue49D5T52.property
    | ⟨53, _⟩ => cyclotomicValue49D5T53.property
    | ⟨54, _⟩ => cyclotomicValue49D5T54.property
    | ⟨55, _⟩ => cyclotomicValue49D5T55.property
    | ⟨56, _⟩ => cyclotomicValue49D5T56.property
    | ⟨57, _⟩ => cyclotomicValue49D5T57.property
    | ⟨58, _⟩ => cyclotomicValue49D5T58.property
    | ⟨59, _⟩ => cyclotomicValue49D5T59.property
    | ⟨60, _⟩ => cyclotomicValue49D5T60.property
    | ⟨61, _⟩ => cyclotomicValue49D5T61.property
    | ⟨62, _⟩ => cyclotomicValue49D5T62.property
    | ⟨63, _⟩ => cyclotomicValue49D5T63.property
    | ⟨64, _⟩ => cyclotomicValue49D5T64.property
    | ⟨65, _⟩ => cyclotomicValue49D5T65.property
    | ⟨66, _⟩ => cyclotomicValue49D5T66.property
    | ⟨67, _⟩ => cyclotomicValue49D5T67.property
    | ⟨68, _⟩ => cyclotomicValue49D5T68.property
    | ⟨69, _⟩ => cyclotomicValue49D5T69.property
    | ⟨70, _⟩ => cyclotomicValue49D5T70.property
    | ⟨71, _⟩ => cyclotomicValue49D5T71.property
    | ⟨72, _⟩ => cyclotomicValue49D5T72.property
    | ⟨73, _⟩ => cyclotomicValue49D5T73.property
    | ⟨74, _⟩ => cyclotomicValue49D5T74.property
    | ⟨75, _⟩ => cyclotomicValue49D5T75.property
    | ⟨k+76, hk⟩ => False.elim (by change k+76 < 76 at hk; omega)

noncomputable def cyclotomicProduct49D5 : GridRow grid49 5 :=
  GroupProduct.signedRow (grid:=grid49) (a:=2) (b:=3) Cyclotomic49.plan row49_2 row49_3 false (by intro h; cases h) cyclotomicSamples49D5 (fun t ht => storedPoints49D5 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples49D6 : ℕ → ℕ
  | 0 => cyclotomicValue49D6T0.val
  | 1 => cyclotomicValue49D6T1.val
  | 2 => cyclotomicValue49D6T2.val
  | 3 => cyclotomicValue49D6T3.val
  | 4 => cyclotomicValue49D6T4.val
  | 5 => cyclotomicValue49D6T5.val
  | 6 => cyclotomicValue49D6T6.val
  | 7 => cyclotomicValue49D6T7.val
  | 8 => cyclotomicValue49D6T8.val
  | 9 => cyclotomicValue49D6T9.val
  | 10 => cyclotomicValue49D6T10.val
  | 11 => cyclotomicValue49D6T11.val
  | 12 => cyclotomicValue49D6T12.val
  | 13 => cyclotomicValue49D6T13.val
  | 14 => cyclotomicValue49D6T14.val
  | 15 => cyclotomicValue49D6T15.val
  | 16 => cyclotomicValue49D6T16.val
  | 17 => cyclotomicValue49D6T17.val
  | 18 => cyclotomicValue49D6T18.val
  | 19 => cyclotomicValue49D6T19.val
  | 20 => cyclotomicValue49D6T20.val
  | 21 => cyclotomicValue49D6T21.val
  | 22 => cyclotomicValue49D6T22.val
  | 23 => cyclotomicValue49D6T23.val
  | 24 => cyclotomicValue49D6T24.val
  | 25 => cyclotomicValue49D6T25.val
  | 26 => cyclotomicValue49D6T26.val
  | 27 => cyclotomicValue49D6T27.val
  | 28 => cyclotomicValue49D6T28.val
  | 29 => cyclotomicValue49D6T29.val
  | 30 => cyclotomicValue49D6T30.val
  | 31 => cyclotomicValue49D6T31.val
  | 32 => cyclotomicValue49D6T32.val
  | 33 => cyclotomicValue49D6T33.val
  | 34 => cyclotomicValue49D6T34.val
  | 35 => cyclotomicValue49D6T35.val
  | 36 => cyclotomicValue49D6T36.val
  | 37 => cyclotomicValue49D6T37.val
  | 38 => cyclotomicValue49D6T38.val
  | 39 => cyclotomicValue49D6T39.val
  | 40 => cyclotomicValue49D6T40.val
  | 41 => cyclotomicValue49D6T41.val
  | 42 => cyclotomicValue49D6T42.val
  | 43 => cyclotomicValue49D6T43.val
  | 44 => cyclotomicValue49D6T44.val
  | 45 => cyclotomicValue49D6T45.val
  | 46 => cyclotomicValue49D6T46.val
  | 47 => cyclotomicValue49D6T47.val
  | 48 => cyclotomicValue49D6T48.val
  | 49 => cyclotomicValue49D6T49.val
  | 50 => cyclotomicValue49D6T50.val
  | 51 => cyclotomicValue49D6T51.val
  | 52 => cyclotomicValue49D6T52.val
  | 53 => cyclotomicValue49D6T53.val
  | 54 => cyclotomicValue49D6T54.val
  | 55 => cyclotomicValue49D6T55.val
  | 56 => cyclotomicValue49D6T56.val
  | 57 => cyclotomicValue49D6T57.val
  | 58 => cyclotomicValue49D6T58.val
  | 59 => cyclotomicValue49D6T59.val
  | 60 => cyclotomicValue49D6T60.val
  | 61 => cyclotomicValue49D6T61.val
  | 62 => cyclotomicValue49D6T62.val
  | 63 => cyclotomicValue49D6T63.val
  | 64 => cyclotomicValue49D6T64.val
  | 65 => cyclotomicValue49D6T65.val
  | 66 => cyclotomicValue49D6T66.val
  | 67 => cyclotomicValue49D6T67.val
  | 68 => cyclotomicValue49D6T68.val
  | 69 => cyclotomicValue49D6T69.val
  | 70 => cyclotomicValue49D6T70.val
  | 71 => cyclotomicValue49D6T71.val
  | 72 => cyclotomicValue49D6T72.val
  | 73 => cyclotomicValue49D6T73.val
  | 74 => cyclotomicValue49D6T74.val
  | 75 => cyclotomicValue49D6T75.val
  | _ => 0

private theorem storedPoints49D6 : ∀ t : Fin 76, cyclotomicSamples49D6 t.val = cyclotomicPoint49D6 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue49D6T0.property
    | ⟨1, _⟩ => cyclotomicValue49D6T1.property
    | ⟨2, _⟩ => cyclotomicValue49D6T2.property
    | ⟨3, _⟩ => cyclotomicValue49D6T3.property
    | ⟨4, _⟩ => cyclotomicValue49D6T4.property
    | ⟨5, _⟩ => cyclotomicValue49D6T5.property
    | ⟨6, _⟩ => cyclotomicValue49D6T6.property
    | ⟨7, _⟩ => cyclotomicValue49D6T7.property
    | ⟨8, _⟩ => cyclotomicValue49D6T8.property
    | ⟨9, _⟩ => cyclotomicValue49D6T9.property
    | ⟨10, _⟩ => cyclotomicValue49D6T10.property
    | ⟨11, _⟩ => cyclotomicValue49D6T11.property
    | ⟨12, _⟩ => cyclotomicValue49D6T12.property
    | ⟨13, _⟩ => cyclotomicValue49D6T13.property
    | ⟨14, _⟩ => cyclotomicValue49D6T14.property
    | ⟨15, _⟩ => cyclotomicValue49D6T15.property
    | ⟨16, _⟩ => cyclotomicValue49D6T16.property
    | ⟨17, _⟩ => cyclotomicValue49D6T17.property
    | ⟨18, _⟩ => cyclotomicValue49D6T18.property
    | ⟨19, _⟩ => cyclotomicValue49D6T19.property
    | ⟨20, _⟩ => cyclotomicValue49D6T20.property
    | ⟨21, _⟩ => cyclotomicValue49D6T21.property
    | ⟨22, _⟩ => cyclotomicValue49D6T22.property
    | ⟨23, _⟩ => cyclotomicValue49D6T23.property
    | ⟨24, _⟩ => cyclotomicValue49D6T24.property
    | ⟨25, _⟩ => cyclotomicValue49D6T25.property
    | ⟨26, _⟩ => cyclotomicValue49D6T26.property
    | ⟨27, _⟩ => cyclotomicValue49D6T27.property
    | ⟨28, _⟩ => cyclotomicValue49D6T28.property
    | ⟨29, _⟩ => cyclotomicValue49D6T29.property
    | ⟨30, _⟩ => cyclotomicValue49D6T30.property
    | ⟨31, _⟩ => cyclotomicValue49D6T31.property
    | ⟨32, _⟩ => cyclotomicValue49D6T32.property
    | ⟨33, _⟩ => cyclotomicValue49D6T33.property
    | ⟨34, _⟩ => cyclotomicValue49D6T34.property
    | ⟨35, _⟩ => cyclotomicValue49D6T35.property
    | ⟨36, _⟩ => cyclotomicValue49D6T36.property
    | ⟨37, _⟩ => cyclotomicValue49D6T37.property
    | ⟨38, _⟩ => cyclotomicValue49D6T38.property
    | ⟨39, _⟩ => cyclotomicValue49D6T39.property
    | ⟨40, _⟩ => cyclotomicValue49D6T40.property
    | ⟨41, _⟩ => cyclotomicValue49D6T41.property
    | ⟨42, _⟩ => cyclotomicValue49D6T42.property
    | ⟨43, _⟩ => cyclotomicValue49D6T43.property
    | ⟨44, _⟩ => cyclotomicValue49D6T44.property
    | ⟨45, _⟩ => cyclotomicValue49D6T45.property
    | ⟨46, _⟩ => cyclotomicValue49D6T46.property
    | ⟨47, _⟩ => cyclotomicValue49D6T47.property
    | ⟨48, _⟩ => cyclotomicValue49D6T48.property
    | ⟨49, _⟩ => cyclotomicValue49D6T49.property
    | ⟨50, _⟩ => cyclotomicValue49D6T50.property
    | ⟨51, _⟩ => cyclotomicValue49D6T51.property
    | ⟨52, _⟩ => cyclotomicValue49D6T52.property
    | ⟨53, _⟩ => cyclotomicValue49D6T53.property
    | ⟨54, _⟩ => cyclotomicValue49D6T54.property
    | ⟨55, _⟩ => cyclotomicValue49D6T55.property
    | ⟨56, _⟩ => cyclotomicValue49D6T56.property
    | ⟨57, _⟩ => cyclotomicValue49D6T57.property
    | ⟨58, _⟩ => cyclotomicValue49D6T58.property
    | ⟨59, _⟩ => cyclotomicValue49D6T59.property
    | ⟨60, _⟩ => cyclotomicValue49D6T60.property
    | ⟨61, _⟩ => cyclotomicValue49D6T61.property
    | ⟨62, _⟩ => cyclotomicValue49D6T62.property
    | ⟨63, _⟩ => cyclotomicValue49D6T63.property
    | ⟨64, _⟩ => cyclotomicValue49D6T64.property
    | ⟨65, _⟩ => cyclotomicValue49D6T65.property
    | ⟨66, _⟩ => cyclotomicValue49D6T66.property
    | ⟨67, _⟩ => cyclotomicValue49D6T67.property
    | ⟨68, _⟩ => cyclotomicValue49D6T68.property
    | ⟨69, _⟩ => cyclotomicValue49D6T69.property
    | ⟨70, _⟩ => cyclotomicValue49D6T70.property
    | ⟨71, _⟩ => cyclotomicValue49D6T71.property
    | ⟨72, _⟩ => cyclotomicValue49D6T72.property
    | ⟨73, _⟩ => cyclotomicValue49D6T73.property
    | ⟨74, _⟩ => cyclotomicValue49D6T74.property
    | ⟨75, _⟩ => cyclotomicValue49D6T75.property
    | ⟨k+76, hk⟩ => False.elim (by change k+76 < 76 at hk; omega)

noncomputable def cyclotomicProduct49D6 : GridRow grid49 6 :=
  GroupProduct.signedRow (grid:=grid49) (a:=3) (b:=3) Cyclotomic49.plan row49_3 row49_3 true (fun _ => rfl) cyclotomicSamples49D6 (fun t ht => storedPoints49D6 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples49D7 : ℕ → ℕ
  | 0 => cyclotomicValue49D7T0.val
  | 1 => cyclotomicValue49D7T1.val
  | 2 => cyclotomicValue49D7T2.val
  | 3 => cyclotomicValue49D7T3.val
  | 4 => cyclotomicValue49D7T4.val
  | 5 => cyclotomicValue49D7T5.val
  | 6 => cyclotomicValue49D7T6.val
  | 7 => cyclotomicValue49D7T7.val
  | 8 => cyclotomicValue49D7T8.val
  | 9 => cyclotomicValue49D7T9.val
  | 10 => cyclotomicValue49D7T10.val
  | 11 => cyclotomicValue49D7T11.val
  | 12 => cyclotomicValue49D7T12.val
  | 13 => cyclotomicValue49D7T13.val
  | 14 => cyclotomicValue49D7T14.val
  | 15 => cyclotomicValue49D7T15.val
  | 16 => cyclotomicValue49D7T16.val
  | 17 => cyclotomicValue49D7T17.val
  | 18 => cyclotomicValue49D7T18.val
  | 19 => cyclotomicValue49D7T19.val
  | 20 => cyclotomicValue49D7T20.val
  | 21 => cyclotomicValue49D7T21.val
  | 22 => cyclotomicValue49D7T22.val
  | 23 => cyclotomicValue49D7T23.val
  | 24 => cyclotomicValue49D7T24.val
  | 25 => cyclotomicValue49D7T25.val
  | 26 => cyclotomicValue49D7T26.val
  | 27 => cyclotomicValue49D7T27.val
  | 28 => cyclotomicValue49D7T28.val
  | 29 => cyclotomicValue49D7T29.val
  | 30 => cyclotomicValue49D7T30.val
  | 31 => cyclotomicValue49D7T31.val
  | 32 => cyclotomicValue49D7T32.val
  | 33 => cyclotomicValue49D7T33.val
  | 34 => cyclotomicValue49D7T34.val
  | 35 => cyclotomicValue49D7T35.val
  | 36 => cyclotomicValue49D7T36.val
  | 37 => cyclotomicValue49D7T37.val
  | 38 => cyclotomicValue49D7T38.val
  | 39 => cyclotomicValue49D7T39.val
  | 40 => cyclotomicValue49D7T40.val
  | 41 => cyclotomicValue49D7T41.val
  | 42 => cyclotomicValue49D7T42.val
  | 43 => cyclotomicValue49D7T43.val
  | 44 => cyclotomicValue49D7T44.val
  | 45 => cyclotomicValue49D7T45.val
  | 46 => cyclotomicValue49D7T46.val
  | 47 => cyclotomicValue49D7T47.val
  | 48 => cyclotomicValue49D7T48.val
  | 49 => cyclotomicValue49D7T49.val
  | 50 => cyclotomicValue49D7T50.val
  | 51 => cyclotomicValue49D7T51.val
  | 52 => cyclotomicValue49D7T52.val
  | 53 => cyclotomicValue49D7T53.val
  | 54 => cyclotomicValue49D7T54.val
  | 55 => cyclotomicValue49D7T55.val
  | 56 => cyclotomicValue49D7T56.val
  | 57 => cyclotomicValue49D7T57.val
  | 58 => cyclotomicValue49D7T58.val
  | 59 => cyclotomicValue49D7T59.val
  | 60 => cyclotomicValue49D7T60.val
  | 61 => cyclotomicValue49D7T61.val
  | 62 => cyclotomicValue49D7T62.val
  | 63 => cyclotomicValue49D7T63.val
  | 64 => cyclotomicValue49D7T64.val
  | 65 => cyclotomicValue49D7T65.val
  | 66 => cyclotomicValue49D7T66.val
  | 67 => cyclotomicValue49D7T67.val
  | 68 => cyclotomicValue49D7T68.val
  | 69 => cyclotomicValue49D7T69.val
  | 70 => cyclotomicValue49D7T70.val
  | 71 => cyclotomicValue49D7T71.val
  | 72 => cyclotomicValue49D7T72.val
  | 73 => cyclotomicValue49D7T73.val
  | 74 => cyclotomicValue49D7T74.val
  | 75 => cyclotomicValue49D7T75.val
  | _ => 0

private theorem storedPoints49D7 : ∀ t : Fin 76, cyclotomicSamples49D7 t.val = cyclotomicPoint49D7 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue49D7T0.property
    | ⟨1, _⟩ => cyclotomicValue49D7T1.property
    | ⟨2, _⟩ => cyclotomicValue49D7T2.property
    | ⟨3, _⟩ => cyclotomicValue49D7T3.property
    | ⟨4, _⟩ => cyclotomicValue49D7T4.property
    | ⟨5, _⟩ => cyclotomicValue49D7T5.property
    | ⟨6, _⟩ => cyclotomicValue49D7T6.property
    | ⟨7, _⟩ => cyclotomicValue49D7T7.property
    | ⟨8, _⟩ => cyclotomicValue49D7T8.property
    | ⟨9, _⟩ => cyclotomicValue49D7T9.property
    | ⟨10, _⟩ => cyclotomicValue49D7T10.property
    | ⟨11, _⟩ => cyclotomicValue49D7T11.property
    | ⟨12, _⟩ => cyclotomicValue49D7T12.property
    | ⟨13, _⟩ => cyclotomicValue49D7T13.property
    | ⟨14, _⟩ => cyclotomicValue49D7T14.property
    | ⟨15, _⟩ => cyclotomicValue49D7T15.property
    | ⟨16, _⟩ => cyclotomicValue49D7T16.property
    | ⟨17, _⟩ => cyclotomicValue49D7T17.property
    | ⟨18, _⟩ => cyclotomicValue49D7T18.property
    | ⟨19, _⟩ => cyclotomicValue49D7T19.property
    | ⟨20, _⟩ => cyclotomicValue49D7T20.property
    | ⟨21, _⟩ => cyclotomicValue49D7T21.property
    | ⟨22, _⟩ => cyclotomicValue49D7T22.property
    | ⟨23, _⟩ => cyclotomicValue49D7T23.property
    | ⟨24, _⟩ => cyclotomicValue49D7T24.property
    | ⟨25, _⟩ => cyclotomicValue49D7T25.property
    | ⟨26, _⟩ => cyclotomicValue49D7T26.property
    | ⟨27, _⟩ => cyclotomicValue49D7T27.property
    | ⟨28, _⟩ => cyclotomicValue49D7T28.property
    | ⟨29, _⟩ => cyclotomicValue49D7T29.property
    | ⟨30, _⟩ => cyclotomicValue49D7T30.property
    | ⟨31, _⟩ => cyclotomicValue49D7T31.property
    | ⟨32, _⟩ => cyclotomicValue49D7T32.property
    | ⟨33, _⟩ => cyclotomicValue49D7T33.property
    | ⟨34, _⟩ => cyclotomicValue49D7T34.property
    | ⟨35, _⟩ => cyclotomicValue49D7T35.property
    | ⟨36, _⟩ => cyclotomicValue49D7T36.property
    | ⟨37, _⟩ => cyclotomicValue49D7T37.property
    | ⟨38, _⟩ => cyclotomicValue49D7T38.property
    | ⟨39, _⟩ => cyclotomicValue49D7T39.property
    | ⟨40, _⟩ => cyclotomicValue49D7T40.property
    | ⟨41, _⟩ => cyclotomicValue49D7T41.property
    | ⟨42, _⟩ => cyclotomicValue49D7T42.property
    | ⟨43, _⟩ => cyclotomicValue49D7T43.property
    | ⟨44, _⟩ => cyclotomicValue49D7T44.property
    | ⟨45, _⟩ => cyclotomicValue49D7T45.property
    | ⟨46, _⟩ => cyclotomicValue49D7T46.property
    | ⟨47, _⟩ => cyclotomicValue49D7T47.property
    | ⟨48, _⟩ => cyclotomicValue49D7T48.property
    | ⟨49, _⟩ => cyclotomicValue49D7T49.property
    | ⟨50, _⟩ => cyclotomicValue49D7T50.property
    | ⟨51, _⟩ => cyclotomicValue49D7T51.property
    | ⟨52, _⟩ => cyclotomicValue49D7T52.property
    | ⟨53, _⟩ => cyclotomicValue49D7T53.property
    | ⟨54, _⟩ => cyclotomicValue49D7T54.property
    | ⟨55, _⟩ => cyclotomicValue49D7T55.property
    | ⟨56, _⟩ => cyclotomicValue49D7T56.property
    | ⟨57, _⟩ => cyclotomicValue49D7T57.property
    | ⟨58, _⟩ => cyclotomicValue49D7T58.property
    | ⟨59, _⟩ => cyclotomicValue49D7T59.property
    | ⟨60, _⟩ => cyclotomicValue49D7T60.property
    | ⟨61, _⟩ => cyclotomicValue49D7T61.property
    | ⟨62, _⟩ => cyclotomicValue49D7T62.property
    | ⟨63, _⟩ => cyclotomicValue49D7T63.property
    | ⟨64, _⟩ => cyclotomicValue49D7T64.property
    | ⟨65, _⟩ => cyclotomicValue49D7T65.property
    | ⟨66, _⟩ => cyclotomicValue49D7T66.property
    | ⟨67, _⟩ => cyclotomicValue49D7T67.property
    | ⟨68, _⟩ => cyclotomicValue49D7T68.property
    | ⟨69, _⟩ => cyclotomicValue49D7T69.property
    | ⟨70, _⟩ => cyclotomicValue49D7T70.property
    | ⟨71, _⟩ => cyclotomicValue49D7T71.property
    | ⟨72, _⟩ => cyclotomicValue49D7T72.property
    | ⟨73, _⟩ => cyclotomicValue49D7T73.property
    | ⟨74, _⟩ => cyclotomicValue49D7T74.property
    | ⟨75, _⟩ => cyclotomicValue49D7T75.property
    | ⟨k+76, hk⟩ => False.elim (by change k+76 < 76 at hk; omega)

noncomputable def cyclotomicProduct49D7 : GridRow grid49 7 :=
  GroupProduct.signedRow (grid:=grid49) (a:=3) (b:=4) Cyclotomic49.plan row49_3 row49_4 false (by intro h; cases h) cyclotomicSamples49D7 (fun t ht => storedPoints49D7 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C0 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 0 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C1 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 1 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C2 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 2 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C12 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 12 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C13 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 13 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C14 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 14 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C18 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 18 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C19 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 19 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C20 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 20 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C21 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 21 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C22 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 22 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C23 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 23 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C27 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 27 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C28 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 28 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C29 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 29 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C3 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 3 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C4 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 4 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C5 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 5 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C30 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 30 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C31 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 31 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C32 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 32 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C33 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 33 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C34 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 34 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C35 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 35 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C36 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 36 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C37 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 37 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C38 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 38 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C39 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 39 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C40 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 40 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C41 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 41 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C9 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 9 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C10 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 10 cyclotomicSamples49D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D5C11 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 5) 11 cyclotomicSamples49D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C0 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 0 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C1 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 1 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C2 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 2 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C12 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 12 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C13 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 13 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C14 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 14 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C15 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 15 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C16 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 16 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C17 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 17 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C21 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 21 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C22 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 22 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C23 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 23 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C24 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 24 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C25 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 25 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C26 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 26 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C27 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 27 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C28 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 28 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C29 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 29 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C3 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 3 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C4 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 4 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C5 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 5 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C36 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 36 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C37 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 37 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C38 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 38 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C39 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 39 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C40 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 40 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C41 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 41 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C6 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 6 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C7 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 7 cyclotomicSamples49D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D6C8 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 6) 8 cyclotomicSamples49D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C0 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 0 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C1 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 1 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C2 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 2 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C15 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 15 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C16 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 16 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C17 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 17 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C18 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 18 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C19 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 19 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C20 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 20 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C21 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 21 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C22 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 22 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C23 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 23 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C24 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 24 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C25 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 25 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C26 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 26 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C30 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 30 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C31 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 31 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C32 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 32 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C33 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 33 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C34 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 34 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C35 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 35 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C36 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 36 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C37 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 37 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C38 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 38 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C39 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 39 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C40 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 40 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C41 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 41 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C6 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 6 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C7 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 7 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C8 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 8 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C9 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 9 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C10 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 10 cyclotomicSamples49D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn49D7C11 := savedNatural (GroupProduct.signedResult Cyclotomic49.plan (26*gridSpan grid49 7) 11 cyclotomicSamples49D7)

end Goldbach.SmallCompositeAP.SortedRows
end

import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources36
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources51
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources58

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T0 := savedNatural (cyclotomicPoint39D2 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T1 := savedNatural (cyclotomicPoint39D2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T2 := savedNatural (cyclotomicPoint39D2 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T18 := savedNatural (cyclotomicPoint39D2 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T19 := savedNatural (cyclotomicPoint39D2 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T20 := savedNatural (cyclotomicPoint39D2 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T21 := savedNatural (cyclotomicPoint39D2 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T22 := savedNatural (cyclotomicPoint39D2 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T23 := savedNatural (cyclotomicPoint39D2 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P0S0G0Details
end SourceIntervalBlock39P0S0G0Details
open SourceIntervalBlock39P0S0G0Details

private noncomputable def SourceIntervalBlock39P0S0G0Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 65528) :=
  regionSpec39.evaluateLocal 0 0 u regionGeometry39P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partFalse0 := (block false 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partFalse1 := (block false 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partFalse2 := (block false 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partFalse3 := (block false 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partFalse4 := (block false 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partFalse5 := (block false 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partFalse6 := (block false 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partFalse7 := (block false 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S0G0False : TargetPiece regionSpec39.width (regionSpec39.cell 0 0 false) 0 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partTrue0 := (block true 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partTrue1 := (block true 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partTrue2 := (block true 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partTrue3 := (block true 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partTrue4 := (block true 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partTrue5 := (block true 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partTrue6 := (block true 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G0Details.partTrue7 := (block true 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S0G0True : TargetPiece regionSpec39.width (regionSpec39.cell 0 0 true) 0 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P0S0G1Details
end SourceIntervalBlock39P0S0G1Details
open SourceIntervalBlock39P0S0G1Details

private noncomputable def SourceIntervalBlock39P0S0G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 65528) :=
  regionSpec39.evaluateLocal 0 0 u regionGeometry39P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partFalse7 := (block false 61440 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S0G1False : TargetPiece regionSpec39.width (regionSpec39.cell 0 0 false) 32768 30720 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G1Details.partTrue7 := (block true 61440 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S0G1True : TargetPiece regionSpec39.width (regionSpec39.cell 0 0 true) 32768 30720 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P0S0G2Details
end SourceIntervalBlock39P0S0G2Details
open SourceIntervalBlock39P0S0G2Details

private noncomputable def SourceIntervalBlock39P0S0G2Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 65528) :=
  regionSpec39.evaluateLocal 0 0 u regionGeometry39P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partFalse0 := (block false 63488 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partFalse1 := (block false 64512 9 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partFalse2 := (block false 65024 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partFalse3 := (block false 65280 7 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partFalse4 := (block false 65408 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partFalse5 := (block false 65472 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partFalse6 := (block false 65504 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partFalse7 := (block false 65520 3 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S0G2False : TargetPiece regionSpec39.width (regionSpec39.cell 0 0 false) 63488 2040 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partTrue0 := (block true 63488 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partTrue1 := (block true 64512 9 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partTrue2 := (block true 65024 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partTrue3 := (block true 65280 7 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partTrue4 := (block true 65408 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partTrue5 := (block true 65472 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partTrue6 := (block true 65504 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S0G2Details.partTrue7 := (block true 65520 3 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S0G2True : TargetPiece regionSpec39.width (regionSpec39.cell 0 0 true) 63488 2040 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P0S2G0Details
end SourceIntervalBlock39P0S2G0Details
open SourceIntervalBlock39P0S2G0Details

private noncomputable def SourceIntervalBlock39P0S2G0Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec39.evaluateLocal 0 2 u regionGeometry39P0S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partFalse0 := (block false 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partFalse1 := (block false 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partFalse2 := (block false 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partFalse3 := (block false 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partFalse4 := (block false 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partFalse5 := (block false 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partFalse6 := (block false 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partFalse7 := (block false 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S2G0False : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 false) 0 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partTrue0 := (block true 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partTrue1 := (block true 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partTrue2 := (block true 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partTrue3 := (block true 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partTrue4 := (block true 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partTrue5 := (block true 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partTrue6 := (block true 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G0Details.partTrue7 := (block true 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S2G0True : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 true) 0 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P0S2G2Details
end SourceIntervalBlock39P0S2G2Details
open SourceIntervalBlock39P0S2G2Details

private noncomputable def SourceIntervalBlock39P0S2G2Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec39.evaluateLocal 0 2 u regionGeometry39P0S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partFalse0 := (block false 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partFalse1 := (block false 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partFalse2 := (block false 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partFalse3 := (block false 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partFalse4 := (block false 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partFalse5 := (block false 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partFalse6 := (block false 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partFalse7 := (block false 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S2G2False : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 false) 65536 19776 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partTrue0 := (block true 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partTrue1 := (block true 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partTrue2 := (block true 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partTrue3 := (block true 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partTrue4 := (block true 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partTrue5 := (block true 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partTrue6 := (block true 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G2Details.partTrue7 := (block true 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S2G2True : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 true) 65536 19776 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_1_1_false : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 1 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters39_correct 1 1 false)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_1_1_true : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 1 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters39_correct 1 1 true)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase39P1S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤85363)
    (value : {v : ℕ // v=(regionSpec39.evaluateLocal 1 2 u regionGeometry39P1S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec39.evaluateLocal 1 2 u regionGeometry39P1S2 d a h).withValue value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower0 := store false 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower4096 := store false 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower8192 := store false 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower12288 := store false 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower16384 := store false 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower20480 := store false 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower24576 := store false 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower28672 := store false 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower32768 := store false 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower36864 := store false 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower40960 := store false 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower45056 := store false 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower49152 := store false 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower53248 := store false 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower57344 := store false 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower61440 := store false 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65536 := store false 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower69632 := store false 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower73728 := store false 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower77824 := store false 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower81920 := store false 81920 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower83968 := store false 83968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower84992 := store false 84992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85248 := store false 85248 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85312 := store false 85312 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85344 := store false 85344 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85360 := store false 85360 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85362 := store false 85362 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec39.width (regionSpec39.cell 1 2 false) 0 85363 :=
  ((((lower0).join ((lower4096).join (lower8192))).join (((lower12288).join (lower16384)).join ((lower20480).join (lower24576)))).join (((lower28672).join ((lower32768).join (lower36864))).join (((lower40960).join (lower45056)).join ((lower49152).join (lower53248))))).join ((((lower57344).join ((lower61440).join (lower65536))).join (((lower69632).join (lower73728)).join ((lower77824).join (lower81920)))).join (((lower83968).join ((lower84992).join (lower85248))).join (((lower85312).join (lower85344)).join ((lower85360).join (lower85362)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper0 := store true 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper4096 := store true 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper8192 := store true 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper12288 := store true 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper16384 := store true 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper20480 := store true 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper24576 := store true 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper28672 := store true 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper32768 := store true 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper36864 := store true 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper40960 := store true 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper45056 := store true 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper49152 := store true 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper53248 := store true 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper57344 := store true 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper61440 := store true 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65536 := store true 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper69632 := store true 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper73728 := store true 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper77824 := store true 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper81920 := store true 81920 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper83968 := store true 83968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper84992 := store true 84992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85248 := store true 85248 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85312 := store true 85312 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85344 := store true 85344 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85360 := store true 85360 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85362 := store true 85362 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec39.width (regionSpec39.cell 1 2 true) 0 85363 :=
  ((((upper0).join ((upper4096).join (upper8192))).join (((upper12288).join (upper16384)).join ((upper20480).join (upper24576)))).join (((upper28672).join ((upper32768).join (upper36864))).join (((upper40960).join (upper45056)).join ((upper49152).join (upper53248))))).join ((((upper57344).join ((upper61440).join (upper65536))).join (((upper69632).join (upper73728)).join ((upper77824).join (upper81920)))).join (((upper83968).join ((upper84992).join (upper85248))).join (((upper85312).join (upper85344)).join ((upper85360).join (upper85362)))))

end Phase39P1S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_1_2_false : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 1 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 2 false Phase39P1S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_1_2_true : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 1 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 2 true Phase39P1S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase39P2S0Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤65528)
    (value : {v : ℕ // v=(regionSpec39.evaluateLocal 2 0 u regionGeometry39P2S0 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec39.evaluateLocal 2 0 u regionGeometry39P2S0 d a h).withValue value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower0 := store false 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower4096 := store false 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower8192 := store false 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower12288 := store false 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower16384 := store false 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower20480 := store false 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower24576 := store false 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower28672 := store false 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower32768 := store false 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower36864 := store false 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower40960 := store false 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower45056 := store false 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower49152 := store false 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower53248 := store false 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower57344 := store false 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower61440 := store false 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower63488 := store false 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower64512 := store false 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65024 := store false 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65280 := store false 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65408 := store false 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65472 := store false 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65504 := store false 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65520 := store false 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec39.width (regionSpec39.cell 2 0 false) 0 65528 :=
  ((((lower0).join ((lower4096).join (lower8192))).join ((lower12288).join ((lower16384).join (lower20480)))).join (((lower24576).join ((lower28672).join (lower32768))).join ((lower36864).join ((lower40960).join (lower45056))))).join ((((lower49152).join ((lower53248).join (lower57344))).join ((lower61440).join ((lower63488).join (lower64512)))).join (((lower65024).join ((lower65280).join (lower65408))).join ((lower65472).join ((lower65504).join (lower65520)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper0 := store true 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper4096 := store true 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper8192 := store true 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper12288 := store true 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper16384 := store true 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper20480 := store true 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper24576 := store true 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper28672 := store true 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper32768 := store true 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper36864 := store true 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper40960 := store true 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper45056 := store true 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper49152 := store true 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper53248 := store true 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper57344 := store true 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper61440 := store true 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper63488 := store true 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper64512 := store true 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65024 := store true 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65280 := store true 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65408 := store true 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65472 := store true 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65504 := store true 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65520 := store true 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec39.width (regionSpec39.cell 2 0 true) 0 65528 :=
  ((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join ((upper36864).join ((upper40960).join (upper45056))))).join ((((upper49152).join ((upper53248).join (upper57344))).join ((upper61440).join ((upper63488).join (upper64512)))).join (((upper65024).join ((upper65280).join (upper65408))).join ((upper65472).join ((upper65504).join (upper65520)))))

end Phase39P2S0Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_2_0_false : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 2 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 2 0 false Phase39P2S0Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_2_0_true : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 2 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 2 0 true Phase39P2S0Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry39P2S2 : regionSpec39.fullGeometry 2 2 :=
  geo262144_2_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase39P3S0Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤65528)
    (value : {v : ℕ // v=(regionSpec39.evaluateLocal 3 0 u regionGeometry39P3S0 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec39.evaluateLocal 3 0 u regionGeometry39P3S0 d a h).withValue value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower0 := store false 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower4096 := store false 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower8192 := store false 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower12288 := store false 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower16384 := store false 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower20480 := store false 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower24576 := store false 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower28672 := store false 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower32768 := store false 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower36864 := store false 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower40960 := store false 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower45056 := store false 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower49152 := store false 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower53248 := store false 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower57344 := store false 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower61440 := store false 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower63488 := store false 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower64512 := store false 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65024 := store false 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65280 := store false 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65408 := store false 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65472 := store false 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65504 := store false 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65520 := store false 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec39.width (regionSpec39.cell 3 0 false) 0 65528 :=
  ((((lower0).join ((lower4096).join (lower8192))).join ((lower12288).join ((lower16384).join (lower20480)))).join (((lower24576).join ((lower28672).join (lower32768))).join ((lower36864).join ((lower40960).join (lower45056))))).join ((((lower49152).join ((lower53248).join (lower57344))).join ((lower61440).join ((lower63488).join (lower64512)))).join (((lower65024).join ((lower65280).join (lower65408))).join ((lower65472).join ((lower65504).join (lower65520)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper0 := store true 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper4096 := store true 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper8192 := store true 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper12288 := store true 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper16384 := store true 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper20480 := store true 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper24576 := store true 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper28672 := store true 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper32768 := store true 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper36864 := store true 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper40960 := store true 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper45056 := store true 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper49152 := store true 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper53248 := store true 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper57344 := store true 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper61440 := store true 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper63488 := store true 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper64512 := store true 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65024 := store true 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65280 := store true 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65408 := store true 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65472 := store true 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65504 := store true 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65520 := store true 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec39.width (regionSpec39.cell 3 0 true) 0 65528 :=
  ((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join ((upper36864).join ((upper40960).join (upper45056))))).join ((((upper49152).join ((upper53248).join (upper57344))).join ((upper61440).join ((upper63488).join (upper64512)))).join (((upper65024).join ((upper65280).join (upper65408))).join ((upper65472).join ((upper65504).join (upper65520)))))

end Phase39P3S0Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_3_0_false : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 3 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 3 0 false Phase39P3S0Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_3_0_true : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 3 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 3 0 true Phase39P3S0Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase39P3S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤85362)
    (value : {v : ℕ // v=(regionSpec39.evaluateLocal 3 2 u regionGeometry39P3S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec39.evaluateLocal 3 2 u regionGeometry39P3S2 d a h).withValue value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower0 := store false 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower4096 := store false 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower8192 := store false 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower12288 := store false 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower16384 := store false 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower20480 := store false 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower24576 := store false 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower28672 := store false 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower32768 := store false 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower36864 := store false 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower40960 := store false 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower45056 := store false 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower49152 := store false 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower53248 := store false 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower57344 := store false 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower61440 := store false 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65536 := store false 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower69632 := store false 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower73728 := store false 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower77824 := store false 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower81920 := store false 81920 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower83968 := store false 83968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower84992 := store false 84992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85248 := store false 85248 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85312 := store false 85312 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85344 := store false 85344 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85360 := store false 85360 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec39.width (regionSpec39.cell 3 2 false) 0 85362 :=
  ((((lower0).join ((lower4096).join (lower8192))).join ((lower12288).join ((lower16384).join (lower20480)))).join (((lower24576).join ((lower28672).join (lower32768))).join (((lower36864).join (lower40960)).join ((lower45056).join (lower49152))))).join ((((lower53248).join ((lower57344).join (lower61440))).join (((lower65536).join (lower69632)).join ((lower73728).join (lower77824)))).join (((lower81920).join ((lower83968).join (lower84992))).join (((lower85248).join (lower85312)).join ((lower85344).join (lower85360)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper0 := store true 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper4096 := store true 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper8192 := store true 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper12288 := store true 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper16384 := store true 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper20480 := store true 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper24576 := store true 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper28672 := store true 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper32768 := store true 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper36864 := store true 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper40960 := store true 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper45056 := store true 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper49152 := store true 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper53248 := store true 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper57344 := store true 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper61440 := store true 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65536 := store true 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper69632 := store true 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper73728 := store true 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper77824 := store true 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper81920 := store true 81920 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper83968 := store true 83968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper84992 := store true 84992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85248 := store true 85248 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85312 := store true 85312 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85344 := store true 85344 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85360 := store true 85360 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec39.width (regionSpec39.cell 3 2 true) 0 85362 :=
  ((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join (((upper36864).join (upper40960)).join ((upper45056).join (upper49152))))).join ((((upper53248).join ((upper57344).join (upper61440))).join (((upper65536).join (upper69632)).join ((upper73728).join (upper77824)))).join (((upper81920).join ((upper83968).join (upper84992))).join (((upper85248).join (upper85312)).join ((upper85344).join (upper85360)))))

end Phase39P3S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_3_2_false : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 3 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 3 2 false Phase39P3S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_3_2_true : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 3 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 3 2 true Phase39P3S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples39D2 : ℕ → ℕ
  | 0 => cyclotomicValue39D2T0.val
  | 1 => cyclotomicValue39D2T1.val
  | 2 => cyclotomicValue39D2T2.val
  | 3 => cyclotomicValue39D2T3.val
  | 4 => cyclotomicValue39D2T4.val
  | 5 => cyclotomicValue39D2T5.val
  | 6 => cyclotomicValue39D2T6.val
  | 7 => cyclotomicValue39D2T7.val
  | 8 => cyclotomicValue39D2T8.val
  | 9 => cyclotomicValue39D2T9.val
  | 10 => cyclotomicValue39D2T10.val
  | 11 => cyclotomicValue39D2T11.val
  | 12 => cyclotomicValue39D2T12.val
  | 13 => cyclotomicValue39D2T13.val
  | 14 => cyclotomicValue39D2T14.val
  | 15 => cyclotomicValue39D2T15.val
  | 16 => cyclotomicValue39D2T16.val
  | 17 => cyclotomicValue39D2T17.val
  | 18 => cyclotomicValue39D2T18.val
  | 19 => cyclotomicValue39D2T19.val
  | 20 => cyclotomicValue39D2T20.val
  | 21 => cyclotomicValue39D2T21.val
  | 22 => cyclotomicValue39D2T22.val
  | 23 => cyclotomicValue39D2T23.val
  | 24 => cyclotomicValue39D2T24.val
  | 25 => cyclotomicValue39D2T25.val
  | 26 => cyclotomicValue39D2T26.val
  | 27 => cyclotomicValue39D2T27.val
  | 28 => cyclotomicValue39D2T28.val
  | 29 => cyclotomicValue39D2T29.val
  | 30 => cyclotomicValue39D2T30.val
  | 31 => cyclotomicValue39D2T31.val
  | 32 => cyclotomicValue39D2T32.val
  | 33 => cyclotomicValue39D2T33.val
  | 34 => cyclotomicValue39D2T34.val
  | 35 => cyclotomicValue39D2T35.val
  | _ => 0

private theorem storedPoints39D2 : ∀ t : Fin 36, cyclotomicSamples39D2 t.val = cyclotomicPoint39D2 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue39D2T0.property
    | ⟨1, _⟩ => cyclotomicValue39D2T1.property
    | ⟨2, _⟩ => cyclotomicValue39D2T2.property
    | ⟨3, _⟩ => cyclotomicValue39D2T3.property
    | ⟨4, _⟩ => cyclotomicValue39D2T4.property
    | ⟨5, _⟩ => cyclotomicValue39D2T5.property
    | ⟨6, _⟩ => cyclotomicValue39D2T6.property
    | ⟨7, _⟩ => cyclotomicValue39D2T7.property
    | ⟨8, _⟩ => cyclotomicValue39D2T8.property
    | ⟨9, _⟩ => cyclotomicValue39D2T9.property
    | ⟨10, _⟩ => cyclotomicValue39D2T10.property
    | ⟨11, _⟩ => cyclotomicValue39D2T11.property
    | ⟨12, _⟩ => cyclotomicValue39D2T12.property
    | ⟨13, _⟩ => cyclotomicValue39D2T13.property
    | ⟨14, _⟩ => cyclotomicValue39D2T14.property
    | ⟨15, _⟩ => cyclotomicValue39D2T15.property
    | ⟨16, _⟩ => cyclotomicValue39D2T16.property
    | ⟨17, _⟩ => cyclotomicValue39D2T17.property
    | ⟨18, _⟩ => cyclotomicValue39D2T18.property
    | ⟨19, _⟩ => cyclotomicValue39D2T19.property
    | ⟨20, _⟩ => cyclotomicValue39D2T20.property
    | ⟨21, _⟩ => cyclotomicValue39D2T21.property
    | ⟨22, _⟩ => cyclotomicValue39D2T22.property
    | ⟨23, _⟩ => cyclotomicValue39D2T23.property
    | ⟨24, _⟩ => cyclotomicValue39D2T24.property
    | ⟨25, _⟩ => cyclotomicValue39D2T25.property
    | ⟨26, _⟩ => cyclotomicValue39D2T26.property
    | ⟨27, _⟩ => cyclotomicValue39D2T27.property
    | ⟨28, _⟩ => cyclotomicValue39D2T28.property
    | ⟨29, _⟩ => cyclotomicValue39D2T29.property
    | ⟨30, _⟩ => cyclotomicValue39D2T30.property
    | ⟨31, _⟩ => cyclotomicValue39D2T31.property
    | ⟨32, _⟩ => cyclotomicValue39D2T32.property
    | ⟨33, _⟩ => cyclotomicValue39D2T33.property
    | ⟨34, _⟩ => cyclotomicValue39D2T34.property
    | ⟨35, _⟩ => cyclotomicValue39D2T35.property
    | ⟨k+36, hk⟩ => False.elim (by change k+36 < 36 at hk; omega)

noncomputable def cyclotomicProduct39D2 : GridRow grid39 2 :=
  GroupProduct.signedRow (grid:=grid39) (a:=1) (b:=1) Cyclotomic39.plan row39_1 row39_1 true (fun _ => rfl) cyclotomicSamples39D2 (fun t ht => storedPoints39D2 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceInlinePhase39P0S0Details
end SourceInlinePhase39P0S0Details
open SourceInlinePhase39P0S0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlinePhase39P0S0Details.allFalse : TargetPiece regionSpec39.width (regionSpec39.cell 0 0 false) 0 65528 :=
  (intervalBlock39P0S0G0False).join ((intervalBlock39P0S0G1False).join (intervalBlock39P0S0G2False))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inline39P0S0False : {v : ℕ // v=phaseCover regionSpec39.layout regionSpec39.width regionSpec39.phi regionSpec39.error regionSpec39.slope regionSpec39.budget regionSpec39.offset 0 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 0 false allFalse)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlinePhase39P0S0Details.allTrue : TargetPiece regionSpec39.width (regionSpec39.cell 0 0 true) 0 65528 :=
  (intervalBlock39P0S0G0True).join ((intervalBlock39P0S0G1True).join (intervalBlock39P0S0G2True))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inline39P0S0True : {v : ℕ // v=phaseCover regionSpec39.layout regionSpec39.width regionSpec39.phi regionSpec39.error regionSpec39.slope regionSpec39.budget regionSpec39.offset 0 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 0 true allTrue)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceInlinePhase39P0S2Details
end SourceInlinePhase39P0S2Details
open SourceInlinePhase39P0S2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlinePhase39P0S2Details.allFalse : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 false) 0 85363 :=
  ((intervalBlock39P0S2G0False).join (intervalBlock39P0S2G1False)).join ((intervalBlock39P0S2G2False).join (intervalBlock39P0S2G3False))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inline39P0S2False : {v : ℕ // v=phaseCover regionSpec39.layout regionSpec39.width regionSpec39.phi regionSpec39.error regionSpec39.slope regionSpec39.budget regionSpec39.offset 0 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 2 false allFalse)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlinePhase39P0S2Details.allTrue : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 true) 0 85363 :=
  ((intervalBlock39P0S2G0True).join (intervalBlock39P0S2G1True)).join ((intervalBlock39P0S2G2True).join (intervalBlock39P0S2G3True))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inline39P0S2True : {v : ℕ // v=phaseCover regionSpec39.layout regionSpec39.width regionSpec39.phi regionSpec39.error regionSpec39.slope regionSpec39.budget regionSpec39.offset 0 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 2 true allTrue)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase39P2S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤85362)
    (value : {v : ℕ // v=(regionSpec39.evaluateLocal 2 2 u regionGeometry39P2S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec39.evaluateLocal 2 2 u regionGeometry39P2S2 d a h).withValue value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower0 := store false 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower4096 := store false 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower8192 := store false 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower12288 := store false 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower16384 := store false 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower20480 := store false 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower24576 := store false 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower28672 := store false 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower32768 := store false 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower36864 := store false 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower40960 := store false 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower45056 := store false 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower49152 := store false 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower53248 := store false 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower57344 := store false 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower61440 := store false 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65536 := store false 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower69632 := store false 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower73728 := store false 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower77824 := store false 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower81920 := store false 81920 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower83968 := store false 83968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower84992 := store false 84992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85248 := store false 85248 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85312 := store false 85312 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85344 := store false 85344 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85360 := store false 85360 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec39.width (regionSpec39.cell 2 2 false) 0 85362 :=
  ((((lower0).join ((lower4096).join (lower8192))).join ((lower12288).join ((lower16384).join (lower20480)))).join (((lower24576).join ((lower28672).join (lower32768))).join (((lower36864).join (lower40960)).join ((lower45056).join (lower49152))))).join ((((lower53248).join ((lower57344).join (lower61440))).join (((lower65536).join (lower69632)).join ((lower73728).join (lower77824)))).join (((lower81920).join ((lower83968).join (lower84992))).join (((lower85248).join (lower85312)).join ((lower85344).join (lower85360)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper0 := store true 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper4096 := store true 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper8192 := store true 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper12288 := store true 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper16384 := store true 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper20480 := store true 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper24576 := store true 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper28672 := store true 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper32768 := store true 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper36864 := store true 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper40960 := store true 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper45056 := store true 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper49152 := store true 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper53248 := store true 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper57344 := store true 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper61440 := store true 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65536 := store true 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper69632 := store true 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper73728 := store true 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper77824 := store true 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper81920 := store true 81920 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper83968 := store true 83968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper84992 := store true 84992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85248 := store true 85248 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85312 := store true 85312 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85344 := store true 85344 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85360 := store true 85360 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec39.width (regionSpec39.cell 2 2 true) 0 85362 :=
  ((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join (((upper36864).join (upper40960)).join ((upper45056).join (upper49152))))).join ((((upper53248).join ((upper57344).join (upper61440))).join (((upper65536).join (upper69632)).join ((upper73728).join (upper77824)))).join (((upper81920).join ((upper83968).join (upper84992))).join (((upper85248).join (upper85312)).join ((upper85344).join (upper85360)))))

end Phase39P2S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_2_2_false : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 2 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 2 2 false Phase39P2S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue39_2_2_true : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 2 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 2 2 true Phase39P2S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C0 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 0 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C1 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 1 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C2 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 2 cyclotomicSamples39D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C12 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 12 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C13 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 13 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C14 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 14 cyclotomicSamples39D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C15 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 15 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C16 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 16 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C17 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 17 cyclotomicSamples39D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C18 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 18 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C19 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 19 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C20 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 20 cyclotomicSamples39D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C21 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 21 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C22 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 22 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C23 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 23 cyclotomicSamples39D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C3 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 3 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C4 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 4 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C5 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 5 cyclotomicSamples39D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C6 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 6 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C7 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 7 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C8 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 8 cyclotomicSamples39D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C9 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 9 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C10 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 10 cyclotomicSamples39D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D2C11 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 2) 11 cyclotomicSamples39D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue39_0_0_false : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 0 0 false} :=
  inline39P0S0False

noncomputable def phaseValue39_0_0_true : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 0 0 true} :=
  inline39P0S0True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue39_0_2_false : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 0 2 false} :=
  inline39P0S2False

noncomputable def phaseValue39_0_2_true : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 0 2 true} :=
  inline39P0S2True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow39D2 : GridRow grid39 2 :=
  memoGridRow cyclotomicProduct39D2 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn39D2C0
    | ⟨1, _⟩ => cyclotomicColumn39D2C1
    | ⟨2, _⟩ => cyclotomicColumn39D2C2
    | ⟨3, _⟩ => cyclotomicColumn39D2C3
    | ⟨4, _⟩ => cyclotomicColumn39D2C4
    | ⟨5, _⟩ => cyclotomicColumn39D2C5
    | ⟨6, _⟩ => cyclotomicColumn39D2C6
    | ⟨7, _⟩ => cyclotomicColumn39D2C7
    | ⟨8, _⟩ => cyclotomicColumn39D2C8
    | ⟨9, _⟩ => cyclotomicColumn39D2C9
    | ⟨10, _⟩ => cyclotomicColumn39D2C10
    | ⟨11, _⟩ => cyclotomicColumn39D2C11
    | ⟨12, _⟩ => cyclotomicColumn39D2C12
    | ⟨13, _⟩ => cyclotomicColumn39D2C13
    | ⟨14, _⟩ => cyclotomicColumn39D2C14
    | ⟨15, _⟩ => cyclotomicColumn39D2C15
    | ⟨16, _⟩ => cyclotomicColumn39D2C16
    | ⟨17, _⟩ => cyclotomicColumn39D2C17
    | ⟨18, _⟩ => cyclotomicColumn39D2C18
    | ⟨19, _⟩ => cyclotomicColumn39D2C19
    | ⟨20, _⟩ => cyclotomicColumn39D2C20
    | ⟨21, _⟩ => cyclotomicColumn39D2C21
    | ⟨22, _⟩ => cyclotomicColumn39D2C22
    | ⟨23, _⟩ => cyclotomicColumn39D2C23
    | ⟨k+24, hk⟩ => False.elim (by change k+24 < 24 at hk; omega))

noncomputable def row39_2 : GridRow grid39 2 := cyclotomicRow39D2

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint39D3 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic39.plan (26*gridSpan grid39 3) t row39_1.data row39_2.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint39D4 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic39.plan (26*gridSpan grid39 4) t row39_2.data row39_2.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T0 := savedNatural (cyclotomicPoint39D3 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T1 := savedNatural (cyclotomicPoint39D3 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T2 := savedNatural (cyclotomicPoint39D3 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T21 := savedNatural (cyclotomicPoint39D3 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T22 := savedNatural (cyclotomicPoint39D3 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T23 := savedNatural (cyclotomicPoint39D3 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T24 := savedNatural (cyclotomicPoint39D3 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T25 := savedNatural (cyclotomicPoint39D3 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T26 := savedNatural (cyclotomicPoint39D3 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T3 := savedNatural (cyclotomicPoint39D3 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T4 := savedNatural (cyclotomicPoint39D3 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T5 := savedNatural (cyclotomicPoint39D3 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T33 := savedNatural (cyclotomicPoint39D3 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T34 := savedNatural (cyclotomicPoint39D3 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T35 := savedNatural (cyclotomicPoint39D3 35)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T6 := savedNatural (cyclotomicPoint39D3 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T7 := savedNatural (cyclotomicPoint39D3 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T8 := savedNatural (cyclotomicPoint39D3 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T9 := savedNatural (cyclotomicPoint39D3 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T10 := savedNatural (cyclotomicPoint39D3 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D3T11 := savedNatural (cyclotomicPoint39D3 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T0 := savedNatural (cyclotomicPoint39D4 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T1 := savedNatural (cyclotomicPoint39D4 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T2 := savedNatural (cyclotomicPoint39D4 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T21 := savedNatural (cyclotomicPoint39D4 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T22 := savedNatural (cyclotomicPoint39D4 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T23 := savedNatural (cyclotomicPoint39D4 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T27 := savedNatural (cyclotomicPoint39D4 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T28 := savedNatural (cyclotomicPoint39D4 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T29 := savedNatural (cyclotomicPoint39D4 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T33 := savedNatural (cyclotomicPoint39D4 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T34 := savedNatural (cyclotomicPoint39D4 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D4T35 := savedNatural (cyclotomicPoint39D4 35)

end Goldbach.SmallCompositeAP.SortedRows
end

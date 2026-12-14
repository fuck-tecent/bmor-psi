import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources2
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources41

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D2T30 := savedNatural (cyclotomicPoint51D2 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D2T31 := savedNatural (cyclotomicPoint51D2 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D2T32 := savedNatural (cyclotomicPoint51D2 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D2T51 := savedNatural (cyclotomicPoint51D2 51)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D2T52 := savedNatural (cyclotomicPoint51D2 52)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D2T53 := savedNatural (cyclotomicPoint51D2 53)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock25P0S2G1Details
end SourceIntervalBlock25P0S2G1Details
open SourceIntervalBlock25P0S2G1Details

private noncomputable def SourceIntervalBlock25P0S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec25.evaluateLocal 0 2 u regionGeometry25P0S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P0S2G1False : TargetPiece regionSpec25.width (regionSpec25.cell 0 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P0S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P0S2G1True : TargetPiece regionSpec25.width (regionSpec25.cell 0 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock25P2S2G1Details
end SourceIntervalBlock25P2S2G1Details
open SourceIntervalBlock25P2S2G1Details

private noncomputable def SourceIntervalBlock25P2S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec25.evaluateLocal 2 2 u regionGeometry25P2S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P2S2G1False : TargetPiece regionSpec25.width (regionSpec25.cell 2 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P2S2G1True : TargetPiece regionSpec25.width (regionSpec25.cell 2 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock25P2S2G2Details
end SourceIntervalBlock25P2S2G2Details
open SourceIntervalBlock25P2S2G2Details

private noncomputable def SourceIntervalBlock25P2S2G2Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec25.evaluateLocal 2 2 u regionGeometry25P2S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partFalse0 := (block false 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partFalse1 := (block false 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partFalse2 := (block false 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partFalse3 := (block false 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partFalse4 := (block false 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partFalse5 := (block false 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partFalse6 := (block false 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partFalse7 := (block false 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P2S2G2False : TargetPiece regionSpec25.width (regionSpec25.cell 2 2 false) 65536 19776 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partTrue0 := (block true 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partTrue1 := (block true 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partTrue2 := (block true 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partTrue3 := (block true 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partTrue4 := (block true 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partTrue5 := (block true 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partTrue6 := (block true 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P2S2G2Details.partTrue7 := (block true 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P2S2G2True : TargetPiece regionSpec25.width (regionSpec25.cell 2 2 true) 65536 19776 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock25P3S2G0Details
end SourceIntervalBlock25P3S2G0Details
open SourceIntervalBlock25P3S2G0Details

private noncomputable def SourceIntervalBlock25P3S2G0Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec25.evaluateLocal 3 2 u regionGeometry25P3S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partFalse0 := (block false 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partFalse1 := (block false 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partFalse2 := (block false 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partFalse3 := (block false 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partFalse4 := (block false 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partFalse5 := (block false 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partFalse6 := (block false 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partFalse7 := (block false 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P3S2G0False : TargetPiece regionSpec25.width (regionSpec25.cell 3 2 false) 0 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partTrue0 := (block true 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partTrue1 := (block true 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partTrue2 := (block true 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partTrue3 := (block true 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partTrue4 := (block true 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partTrue5 := (block true 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partTrue6 := (block true 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G0Details.partTrue7 := (block true 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P3S2G0True : TargetPiece regionSpec25.width (regionSpec25.cell 3 2 true) 0 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock25P3S2G2Details
end SourceIntervalBlock25P3S2G2Details
open SourceIntervalBlock25P3S2G2Details

private noncomputable def SourceIntervalBlock25P3S2G2Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec25.evaluateLocal 3 2 u regionGeometry25P3S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partFalse0 := (block false 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partFalse1 := (block false 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partFalse2 := (block false 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partFalse3 := (block false 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partFalse4 := (block false 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partFalse5 := (block false 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partFalse6 := (block false 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partFalse7 := (block false 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P3S2G2False : TargetPiece regionSpec25.width (regionSpec25.cell 3 2 false) 65536 19776 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partTrue0 := (block true 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partTrue1 := (block true 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partTrue2 := (block true 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partTrue3 := (block true 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partTrue4 := (block true 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partTrue5 := (block true 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partTrue6 := (block true 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G2Details.partTrue7 := (block true 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P3S2G2True : TargetPiece regionSpec25.width (regionSpec25.cell 3 2 true) 65536 19776 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples51D2 : ℕ → ℕ
  | 0 => cyclotomicValue51D2T0.val
  | 1 => cyclotomicValue51D2T1.val
  | 2 => cyclotomicValue51D2T2.val
  | 3 => cyclotomicValue51D2T3.val
  | 4 => cyclotomicValue51D2T4.val
  | 5 => cyclotomicValue51D2T5.val
  | 6 => cyclotomicValue51D2T6.val
  | 7 => cyclotomicValue51D2T7.val
  | 8 => cyclotomicValue51D2T8.val
  | 9 => cyclotomicValue51D2T9.val
  | 10 => cyclotomicValue51D2T10.val
  | 11 => cyclotomicValue51D2T11.val
  | 12 => cyclotomicValue51D2T12.val
  | 13 => cyclotomicValue51D2T13.val
  | 14 => cyclotomicValue51D2T14.val
  | 15 => cyclotomicValue51D2T15.val
  | 16 => cyclotomicValue51D2T16.val
  | 17 => cyclotomicValue51D2T17.val
  | 18 => cyclotomicValue51D2T18.val
  | 19 => cyclotomicValue51D2T19.val
  | 20 => cyclotomicValue51D2T20.val
  | 21 => cyclotomicValue51D2T21.val
  | 22 => cyclotomicValue51D2T22.val
  | 23 => cyclotomicValue51D2T23.val
  | 24 => cyclotomicValue51D2T24.val
  | 25 => cyclotomicValue51D2T25.val
  | 26 => cyclotomicValue51D2T26.val
  | 27 => cyclotomicValue51D2T27.val
  | 28 => cyclotomicValue51D2T28.val
  | 29 => cyclotomicValue51D2T29.val
  | 30 => cyclotomicValue51D2T30.val
  | 31 => cyclotomicValue51D2T31.val
  | 32 => cyclotomicValue51D2T32.val
  | 33 => cyclotomicValue51D2T33.val
  | 34 => cyclotomicValue51D2T34.val
  | 35 => cyclotomicValue51D2T35.val
  | 36 => cyclotomicValue51D2T36.val
  | 37 => cyclotomicValue51D2T37.val
  | 38 => cyclotomicValue51D2T38.val
  | 39 => cyclotomicValue51D2T39.val
  | 40 => cyclotomicValue51D2T40.val
  | 41 => cyclotomicValue51D2T41.val
  | 42 => cyclotomicValue51D2T42.val
  | 43 => cyclotomicValue51D2T43.val
  | 44 => cyclotomicValue51D2T44.val
  | 45 => cyclotomicValue51D2T45.val
  | 46 => cyclotomicValue51D2T46.val
  | 47 => cyclotomicValue51D2T47.val
  | 48 => cyclotomicValue51D2T48.val
  | 49 => cyclotomicValue51D2T49.val
  | 50 => cyclotomicValue51D2T50.val
  | 51 => cyclotomicValue51D2T51.val
  | 52 => cyclotomicValue51D2T52.val
  | 53 => cyclotomicValue51D2T53.val
  | _ => 0

private theorem storedPoints51D2 : ∀ t : Fin 54, cyclotomicSamples51D2 t.val = cyclotomicPoint51D2 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue51D2T0.property
    | ⟨1, _⟩ => cyclotomicValue51D2T1.property
    | ⟨2, _⟩ => cyclotomicValue51D2T2.property
    | ⟨3, _⟩ => cyclotomicValue51D2T3.property
    | ⟨4, _⟩ => cyclotomicValue51D2T4.property
    | ⟨5, _⟩ => cyclotomicValue51D2T5.property
    | ⟨6, _⟩ => cyclotomicValue51D2T6.property
    | ⟨7, _⟩ => cyclotomicValue51D2T7.property
    | ⟨8, _⟩ => cyclotomicValue51D2T8.property
    | ⟨9, _⟩ => cyclotomicValue51D2T9.property
    | ⟨10, _⟩ => cyclotomicValue51D2T10.property
    | ⟨11, _⟩ => cyclotomicValue51D2T11.property
    | ⟨12, _⟩ => cyclotomicValue51D2T12.property
    | ⟨13, _⟩ => cyclotomicValue51D2T13.property
    | ⟨14, _⟩ => cyclotomicValue51D2T14.property
    | ⟨15, _⟩ => cyclotomicValue51D2T15.property
    | ⟨16, _⟩ => cyclotomicValue51D2T16.property
    | ⟨17, _⟩ => cyclotomicValue51D2T17.property
    | ⟨18, _⟩ => cyclotomicValue51D2T18.property
    | ⟨19, _⟩ => cyclotomicValue51D2T19.property
    | ⟨20, _⟩ => cyclotomicValue51D2T20.property
    | ⟨21, _⟩ => cyclotomicValue51D2T21.property
    | ⟨22, _⟩ => cyclotomicValue51D2T22.property
    | ⟨23, _⟩ => cyclotomicValue51D2T23.property
    | ⟨24, _⟩ => cyclotomicValue51D2T24.property
    | ⟨25, _⟩ => cyclotomicValue51D2T25.property
    | ⟨26, _⟩ => cyclotomicValue51D2T26.property
    | ⟨27, _⟩ => cyclotomicValue51D2T27.property
    | ⟨28, _⟩ => cyclotomicValue51D2T28.property
    | ⟨29, _⟩ => cyclotomicValue51D2T29.property
    | ⟨30, _⟩ => cyclotomicValue51D2T30.property
    | ⟨31, _⟩ => cyclotomicValue51D2T31.property
    | ⟨32, _⟩ => cyclotomicValue51D2T32.property
    | ⟨33, _⟩ => cyclotomicValue51D2T33.property
    | ⟨34, _⟩ => cyclotomicValue51D2T34.property
    | ⟨35, _⟩ => cyclotomicValue51D2T35.property
    | ⟨36, _⟩ => cyclotomicValue51D2T36.property
    | ⟨37, _⟩ => cyclotomicValue51D2T37.property
    | ⟨38, _⟩ => cyclotomicValue51D2T38.property
    | ⟨39, _⟩ => cyclotomicValue51D2T39.property
    | ⟨40, _⟩ => cyclotomicValue51D2T40.property
    | ⟨41, _⟩ => cyclotomicValue51D2T41.property
    | ⟨42, _⟩ => cyclotomicValue51D2T42.property
    | ⟨43, _⟩ => cyclotomicValue51D2T43.property
    | ⟨44, _⟩ => cyclotomicValue51D2T44.property
    | ⟨45, _⟩ => cyclotomicValue51D2T45.property
    | ⟨46, _⟩ => cyclotomicValue51D2T46.property
    | ⟨47, _⟩ => cyclotomicValue51D2T47.property
    | ⟨48, _⟩ => cyclotomicValue51D2T48.property
    | ⟨49, _⟩ => cyclotomicValue51D2T49.property
    | ⟨50, _⟩ => cyclotomicValue51D2T50.property
    | ⟨51, _⟩ => cyclotomicValue51D2T51.property
    | ⟨52, _⟩ => cyclotomicValue51D2T52.property
    | ⟨53, _⟩ => cyclotomicValue51D2T53.property
    | ⟨k+54, hk⟩ => False.elim (by change k+54 < 54 at hk; omega)

noncomputable def cyclotomicProduct51D2 : GridRow grid51 2 :=
  GroupProduct.signedRow (grid:=grid51) (a:=1) (b:=1) Cyclotomic51.plan row51_1 row51_1 true (fun _ => rfl) cyclotomicSamples51D2 (fun t ht => storedPoints51D2 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C0 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 0 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C1 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 1 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C2 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 2 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C12 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 12 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C13 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 13 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C14 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 14 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C15 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 15 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C16 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 16 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C17 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 17 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C18 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 18 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C19 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 19 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C20 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 20 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C21 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 21 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C22 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 22 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C23 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 23 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C24 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 24 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C25 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 25 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C26 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 26 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C27 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 27 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C28 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 28 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C29 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 29 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C3 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 3 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C4 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 4 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C5 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 5 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C30 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 30 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C31 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 31 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C6 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 6 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C7 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 7 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C8 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 8 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C9 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 9 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C10 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 10 cyclotomicSamples51D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn51D2C11 := savedNatural (GroupProduct.signedResult Cyclotomic51.plan (26*gridSpan grid51 2) 11 cyclotomicSamples51D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow51D2 : GridRow grid51 2 :=
  memoGridRow cyclotomicProduct51D2 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn51D2C0
    | ⟨1, _⟩ => cyclotomicColumn51D2C1
    | ⟨2, _⟩ => cyclotomicColumn51D2C2
    | ⟨3, _⟩ => cyclotomicColumn51D2C3
    | ⟨4, _⟩ => cyclotomicColumn51D2C4
    | ⟨5, _⟩ => cyclotomicColumn51D2C5
    | ⟨6, _⟩ => cyclotomicColumn51D2C6
    | ⟨7, _⟩ => cyclotomicColumn51D2C7
    | ⟨8, _⟩ => cyclotomicColumn51D2C8
    | ⟨9, _⟩ => cyclotomicColumn51D2C9
    | ⟨10, _⟩ => cyclotomicColumn51D2C10
    | ⟨11, _⟩ => cyclotomicColumn51D2C11
    | ⟨12, _⟩ => cyclotomicColumn51D2C12
    | ⟨13, _⟩ => cyclotomicColumn51D2C13
    | ⟨14, _⟩ => cyclotomicColumn51D2C14
    | ⟨15, _⟩ => cyclotomicColumn51D2C15
    | ⟨16, _⟩ => cyclotomicColumn51D2C16
    | ⟨17, _⟩ => cyclotomicColumn51D2C17
    | ⟨18, _⟩ => cyclotomicColumn51D2C18
    | ⟨19, _⟩ => cyclotomicColumn51D2C19
    | ⟨20, _⟩ => cyclotomicColumn51D2C20
    | ⟨21, _⟩ => cyclotomicColumn51D2C21
    | ⟨22, _⟩ => cyclotomicColumn51D2C22
    | ⟨23, _⟩ => cyclotomicColumn51D2C23
    | ⟨24, _⟩ => cyclotomicColumn51D2C24
    | ⟨25, _⟩ => cyclotomicColumn51D2C25
    | ⟨26, _⟩ => cyclotomicColumn51D2C26
    | ⟨27, _⟩ => cyclotomicColumn51D2C27
    | ⟨28, _⟩ => cyclotomicColumn51D2C28
    | ⟨29, _⟩ => cyclotomicColumn51D2C29
    | ⟨30, _⟩ => cyclotomicColumn51D2C30
    | ⟨31, _⟩ => cyclotomicColumn51D2C31
    | ⟨k+32, hk⟩ => False.elim (by change k+32 < 32 at hk; omega))

noncomputable def row51_2 : GridRow grid51 2 := cyclotomicRow51D2

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint51D3 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic51.plan (26*gridSpan grid51 3) t row51_1.data row51_2.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint51D4 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic51.plan (26*gridSpan grid51 4) t row51_2.data row51_2.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T0 := savedNatural (cyclotomicPoint51D3 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T1 := savedNatural (cyclotomicPoint51D3 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T2 := savedNatural (cyclotomicPoint51D3 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T18 := savedNatural (cyclotomicPoint51D3 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T19 := savedNatural (cyclotomicPoint51D3 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T20 := savedNatural (cyclotomicPoint51D3 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T21 := savedNatural (cyclotomicPoint51D3 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T22 := savedNatural (cyclotomicPoint51D3 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T23 := savedNatural (cyclotomicPoint51D3 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T27 := savedNatural (cyclotomicPoint51D3 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T28 := savedNatural (cyclotomicPoint51D3 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T29 := savedNatural (cyclotomicPoint51D3 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T42 := savedNatural (cyclotomicPoint51D3 42)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T43 := savedNatural (cyclotomicPoint51D3 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T44 := savedNatural (cyclotomicPoint51D3 44)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T9 := savedNatural (cyclotomicPoint51D3 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T10 := savedNatural (cyclotomicPoint51D3 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D3T11 := savedNatural (cyclotomicPoint51D3 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D4T0 := savedNatural (cyclotomicPoint51D4 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D4T1 := savedNatural (cyclotomicPoint51D4 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue51D4T2 := savedNatural (cyclotomicPoint51D4 2)

end Goldbach.SmallCompositeAP.SortedRows
end

import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources120
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources124
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources126
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources29
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources36
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources43

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue9_1_1_false : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 1 1 false} :=
  vectorValue9P1S1False

noncomputable def phaseValue9_1_1_true : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 1 1 true} :=
  vectorValue9P1S1True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue9_2_1_false : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 2 1 false} :=
  vectorValue9P2S1False

noncomputable def phaseValue9_2_1_true : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 2 1 true} :=
  vectorValue9P2S1True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue9_3_1_false : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 3 1 false} :=
  vectorValue9P3S1False

noncomputable def phaseValue9_3_1_true : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 3 1 true} :=
  vectorValue9P3S1True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples9D3 : ℕ → ℕ
  | 0 => cyclotomicValue9D3T0.val
  | 1 => cyclotomicValue9D3T1.val
  | 2 => cyclotomicValue9D3T2.val
  | 3 => cyclotomicValue9D3T3.val
  | 4 => cyclotomicValue9D3T4.val
  | 5 => cyclotomicValue9D3T5.val
  | 6 => cyclotomicValue9D3T6.val
  | 7 => cyclotomicValue9D3T7.val
  | _ => 0

private theorem storedPoints9D3 : ∀ t : Fin 8, cyclotomicSamples9D3 t.val = cyclotomicPoint9D3 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue9D3T0.property
    | ⟨1, _⟩ => cyclotomicValue9D3T1.property
    | ⟨2, _⟩ => cyclotomicValue9D3T2.property
    | ⟨3, _⟩ => cyclotomicValue9D3T3.property
    | ⟨4, _⟩ => cyclotomicValue9D3T4.property
    | ⟨5, _⟩ => cyclotomicValue9D3T5.property
    | ⟨6, _⟩ => cyclotomicValue9D3T6.property
    | ⟨7, _⟩ => cyclotomicValue9D3T7.property
    | ⟨k+8, hk⟩ => False.elim (by change k+8 < 8 at hk; omega)

noncomputable def cyclotomicProduct9D3 : GridRow grid9 3 :=
  GroupProduct.signedRow (grid:=grid9) (a:=1) (b:=2) Cyclotomic9.plan row9_1 row9_2 false (by intro h; cases h) cyclotomicSamples9D3 (fun t ht => storedPoints9D3 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D4T6 := savedNatural (cyclotomicPoint9D4 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D4T7 := savedNatural (cyclotomicPoint9D4 7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock9P0S0G3Details
end SourceIntervalBlock9P0S0G3Details
open SourceIntervalBlock9P0S0G3Details

private noncomputable def SourceIntervalBlock9P0S0G3Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec9.evaluateLocal 0 0 u regionGeometry9P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partFalse0 := (block false 98304 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partFalse1 := (block false 102400 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partFalse2 := (block false 106496 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partFalse3 := (block false 110592 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partFalse4 := (block false 114688 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partFalse5 := (block false 118784 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partFalse6 := (block false 122880 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partFalse7 := (block false 126976 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G3False : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 false) 98304 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partTrue0 := (block true 98304 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partTrue1 := (block true 102400 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partTrue2 := (block true 106496 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partTrue3 := (block true 110592 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partTrue4 := (block true 114688 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partTrue5 := (block true 118784 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partTrue6 := (block true 122880 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G3Details.partTrue7 := (block true 126976 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G3True : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 true) 98304 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock9P0S0G5Details
end SourceIntervalBlock9P0S0G5Details
open SourceIntervalBlock9P0S0G5Details

private noncomputable def SourceIntervalBlock9P0S0G5Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec9.evaluateLocal 0 0 u regionGeometry9P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partFalse0 := (block false 163840 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partFalse1 := (block false 167936 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partFalse2 := (block false 172032 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partFalse3 := (block false 176128 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partFalse4 := (block false 180224 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partFalse5 := (block false 184320 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partFalse6 := (block false 188416 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partFalse7 := (block false 192512 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G5False : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 false) 163840 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partTrue0 := (block true 163840 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partTrue1 := (block true 167936 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partTrue2 := (block true 172032 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partTrue3 := (block true 176128 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partTrue4 := (block true 180224 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partTrue5 := (block true 184320 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partTrue6 := (block true 188416 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G5Details.partTrue7 := (block true 192512 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G5True : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 true) 163840 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock9P0S0G6Details
end SourceIntervalBlock9P0S0G6Details
open SourceIntervalBlock9P0S0G6Details

private noncomputable def SourceIntervalBlock9P0S0G6Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec9.evaluateLocal 0 0 u regionGeometry9P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partFalse0 := (block false 196608 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partFalse1 := (block false 200704 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partFalse2 := (block false 204800 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partFalse3 := (block false 208896 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partFalse4 := (block false 212992 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partFalse5 := (block false 217088 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partFalse6 := (block false 221184 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partFalse7 := (block false 225280 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G6False : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 false) 196608 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partTrue0 := (block true 196608 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partTrue1 := (block true 200704 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partTrue2 := (block true 204800 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partTrue3 := (block true 208896 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partTrue4 := (block true 212992 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partTrue5 := (block true 217088 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partTrue6 := (block true 221184 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G6Details.partTrue7 := (block true 225280 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G6True : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 true) 196608 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock9P0S0G7Details
end SourceIntervalBlock9P0S0G7Details
open SourceIntervalBlock9P0S0G7Details

private noncomputable def SourceIntervalBlock9P0S0G7Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec9.evaluateLocal 0 0 u regionGeometry9P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partFalse0 := (block false 229376 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partFalse1 := (block false 233472 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partFalse2 := (block false 237568 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partFalse3 := (block false 241664 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partFalse4 := (block false 245760 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partFalse5 := (block false 249856 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partFalse6 := (block false 253952 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partFalse7 := (block false 258048 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G7False : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 false) 229376 30720 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partTrue0 := (block true 229376 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partTrue1 := (block true 233472 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partTrue2 := (block true 237568 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partTrue3 := (block true 241664 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partTrue4 := (block true 245760 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partTrue5 := (block true 249856 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partTrue6 := (block true 253952 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G7Details.partTrue7 := (block true 258048 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G7True : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 true) 229376 30720 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock9P0S0G8Details
end SourceIntervalBlock9P0S0G8Details
open SourceIntervalBlock9P0S0G8Details

private noncomputable def SourceIntervalBlock9P0S0G8Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec9.evaluateLocal 0 0 u regionGeometry9P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partFalse0 := (block false 260096 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partFalse1 := (block false 261120 9 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partFalse2 := (block false 261632 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partFalse3 := (block false 261888 7 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partFalse4 := (block false 262016 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partFalse5 := (block false 262080 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partFalse6 := (block false 262112 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partFalse7 := (block false 262128 2 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G8False : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 false) 260096 2036 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partTrue0 := (block true 260096 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partTrue1 := (block true 261120 9 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partTrue2 := (block true 261632 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partTrue3 := (block true 261888 7 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partTrue4 := (block true 262016 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partTrue5 := (block true 262080 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partTrue6 := (block true 262112 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G8Details.partTrue7 := (block true 262128 2 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G8True : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 true) 260096 2036 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue9P0S1False : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 0 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec9.fullCover 0 1 false geo1048576_0_1 phaseRoom1048576 4 (by decide) (by decide)).property
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue9P0S1True : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 0 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec9.fullCover 0 1 true geo1048576_0_1 phaseRoom1048576 4 (by decide) (by decide)).property
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At864Certificate : PLift (DiscrepancyRange33 864 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At864 : DiscrepancyRange33 864 32 := rankRun33At864Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

private noncomputable def shape39Certificate : PLift (LayoutRoom grid39 bandLayout262144) :=
  ⟨by
  constructor <;> decide +kernel⟩

theorem shape39 : LayoutRoom grid39 bandLayout262144 := shape39Certificate.down

private noncomputable def scanRoom39Certificate : PLift (ScanRoom bandLayout262144) :=
  ⟨by
  unfold ScanRoom
  decide +kernel⟩

theorem scanRoom39 : ScanRoom bandLayout262144 := scanRoom39Certificate.down

noncomputable def sortedTarget39 (u : Bool) (j : ℕ) :=
  coverTarget u 262144 j (enclosedLow seed262144 j) (enclosedEnd seed262144 j) 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset

theorem sorted_band_from_checks39 {a n : ℕ} (ha : a < 39) (hc : a.Coprime 39)
    (checks : LayoutChecks bandLayout262144 39 a sortedTarget39) (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 a n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply bandLayout262144.band_of_checks sortedTarget39 _ checks hl hu
  intro n j low high bin
  dsimp only
  intro lb ub
  exact uniformTable39.cell unit262144 (by decide : 0 < 24) (by decide) wheelStage39.correct
    (by decide) (by decide) (by decide) ha hc (by decide +kernel) (by decide +kernel) (by decide +kernel)
    uniform_density39 low high bin rfl lb ub

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def binWindowTarget9P1S1 : (u : Bool) → BinTarget9 1 1 u
  | false => phaseValue9_1_1_false
  | true => phaseValue9_1_1_true

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def binWindowTarget9P2S1 : (u : Bool) → BinTarget9 2 1 u
  | false => phaseValue9_2_1_false
  | true => phaseValue9_2_1_true

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def binWindowTarget9P3S1 : (u : Bool) → BinTarget9 3 1 u
  | false => phaseValue9_3_1_false
  | true => phaseValue9_3_1_true

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D3C0 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 3) 0 cyclotomicSamples9D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D3C1 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 3) 1 cyclotomicSamples9D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D3C2 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 3) 2 cyclotomicSamples9D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D3C3 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 3) 3 cyclotomicSamples9D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D3C4 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 3) 4 cyclotomicSamples9D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D3C5 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 3) 5 cyclotomicSamples9D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples9D4 : ℕ → ℕ
  | 0 => cyclotomicValue9D4T0.val
  | 1 => cyclotomicValue9D4T1.val
  | 2 => cyclotomicValue9D4T2.val
  | 3 => cyclotomicValue9D4T3.val
  | 4 => cyclotomicValue9D4T4.val
  | 5 => cyclotomicValue9D4T5.val
  | 6 => cyclotomicValue9D4T6.val
  | 7 => cyclotomicValue9D4T7.val
  | _ => 0

private theorem storedPoints9D4 : ∀ t : Fin 8, cyclotomicSamples9D4 t.val = cyclotomicPoint9D4 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue9D4T0.property
    | ⟨1, _⟩ => cyclotomicValue9D4T1.property
    | ⟨2, _⟩ => cyclotomicValue9D4T2.property
    | ⟨3, _⟩ => cyclotomicValue9D4T3.property
    | ⟨4, _⟩ => cyclotomicValue9D4T4.property
    | ⟨5, _⟩ => cyclotomicValue9D4T5.property
    | ⟨6, _⟩ => cyclotomicValue9D4T6.property
    | ⟨7, _⟩ => cyclotomicValue9D4T7.property
    | ⟨k+8, hk⟩ => False.elim (by change k+8 < 8 at hk; omega)

noncomputable def cyclotomicProduct9D4 : GridRow grid9 4 :=
  GroupProduct.signedRow (grid:=grid9) (a:=2) (b:=2) Cyclotomic9.plan row9_2 row9_2 true (fun _ => rfl) cyclotomicSamples9D4 (fun t ht => storedPoints9D4 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue9_0_1_false : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 0 1 false} :=
  vectorValue9P0S1False

noncomputable def phaseValue9_0_1_true : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 0 1 true} :=
  vectorValue9P0S1True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow9D3 : GridRow grid9 3 :=
  memoGridRow cyclotomicProduct9D3 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn9D3C0
    | ⟨1, _⟩ => cyclotomicColumn9D3C1
    | ⟨2, _⟩ => cyclotomicColumn9D3C2
    | ⟨3, _⟩ => cyclotomicColumn9D3C3
    | ⟨4, _⟩ => cyclotomicColumn9D3C4
    | ⟨5, _⟩ => cyclotomicColumn9D3C5
    | ⟨k+6, hk⟩ => False.elim (by change k+6 < 6 at hk; omega))

noncomputable def row9_3 : GridRow grid9 3 := cyclotomicRow9D3

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D4C0 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 4) 0 cyclotomicSamples9D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D4C1 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 4) 1 cyclotomicSamples9D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D4C2 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 4) 2 cyclotomicSamples9D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D4C3 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 4) 3 cyclotomicSamples9D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D4C4 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 4) 4 cyclotomicSamples9D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D4C5 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 4) 5 cyclotomicSamples9D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def binWindowTarget9P0S1 : (u : Bool) → BinTarget9 0 1 u
  | false => phaseValue9_0_1_false
  | true => phaseValue9_0_1_true

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint9D5 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic9.plan (26*gridSpan grid9 5) t row9_2.data row9_3.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint9D6 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic9.plan (26*gridSpan grid9 6) t row9_3.data row9_3.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def savedRow9_3 : RefinedRow9 3 := SortedRows.asRefinedRow9 SortedRows.row9_3

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow9D4 : GridRow grid9 4 :=
  memoGridRow cyclotomicProduct9D4 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn9D4C0
    | ⟨1, _⟩ => cyclotomicColumn9D4C1
    | ⟨2, _⟩ => cyclotomicColumn9D4C2
    | ⟨3, _⟩ => cyclotomicColumn9D4C3
    | ⟨4, _⟩ => cyclotomicColumn9D4C4
    | ⟨5, _⟩ => cyclotomicColumn9D4C5
    | ⟨k+6, hk⟩ => False.elim (by change k+6 < 6 at hk; omega))

noncomputable def row9_4 : GridRow grid9 4 := cyclotomicRow9D4

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D5T0 := savedNatural (cyclotomicPoint9D5 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D5T1 := savedNatural (cyclotomicPoint9D5 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D5T2 := savedNatural (cyclotomicPoint9D5 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D5T3 := savedNatural (cyclotomicPoint9D5 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D5T4 := savedNatural (cyclotomicPoint9D5 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D5T5 := savedNatural (cyclotomicPoint9D5 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D5T6 := savedNatural (cyclotomicPoint9D5 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D5T7 := savedNatural (cyclotomicPoint9D5 7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D6T6 := savedNatural (cyclotomicPoint9D6 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D6T7 := savedNatural (cyclotomicPoint9D6 7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint9D7 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic9.plan (26*gridSpan grid9 7) t row9_3.data row9_4.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def savedRow9_4 : RefinedRow9 4 := SortedRows.asRefinedRow9 SortedRows.row9_4

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples9D5 : ℕ → ℕ
  | 0 => cyclotomicValue9D5T0.val
  | 1 => cyclotomicValue9D5T1.val
  | 2 => cyclotomicValue9D5T2.val
  | 3 => cyclotomicValue9D5T3.val
  | 4 => cyclotomicValue9D5T4.val
  | 5 => cyclotomicValue9D5T5.val
  | 6 => cyclotomicValue9D5T6.val
  | 7 => cyclotomicValue9D5T7.val
  | _ => 0

private theorem storedPoints9D5 : ∀ t : Fin 8, cyclotomicSamples9D5 t.val = cyclotomicPoint9D5 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue9D5T0.property
    | ⟨1, _⟩ => cyclotomicValue9D5T1.property
    | ⟨2, _⟩ => cyclotomicValue9D5T2.property
    | ⟨3, _⟩ => cyclotomicValue9D5T3.property
    | ⟨4, _⟩ => cyclotomicValue9D5T4.property
    | ⟨5, _⟩ => cyclotomicValue9D5T5.property
    | ⟨6, _⟩ => cyclotomicValue9D5T6.property
    | ⟨7, _⟩ => cyclotomicValue9D5T7.property
    | ⟨k+8, hk⟩ => False.elim (by change k+8 < 8 at hk; omega)

noncomputable def cyclotomicProduct9D5 : GridRow grid9 5 :=
  GroupProduct.signedRow (grid:=grid9) (a:=2) (b:=3) Cyclotomic9.plan row9_2 row9_3 false (by intro h; cases h) cyclotomicSamples9D5 (fun t ht => storedPoints9D5 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources17
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources36
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources51

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P1S0G2Details
end SourceIntervalBlock39P1S0G2Details
open SourceIntervalBlock39P1S0G2Details

private noncomputable def SourceIntervalBlock39P1S0G2Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 65528) :=
  regionSpec39.evaluateLocal 1 0 u regionGeometry39P1S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partFalse0 := (block false 63488 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partFalse1 := (block false 64512 9 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partFalse2 := (block false 65024 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partFalse3 := (block false 65280 7 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partFalse4 := (block false 65408 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partFalse5 := (block false 65472 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partFalse6 := (block false 65504 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partFalse7 := (block false 65520 3 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P1S0G2False : TargetPiece regionSpec39.width (regionSpec39.cell 1 0 false) 63488 2040 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partTrue0 := (block true 63488 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partTrue1 := (block true 64512 9 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partTrue2 := (block true 65024 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partTrue3 := (block true 65280 7 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partTrue4 := (block true 65408 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partTrue5 := (block true 65472 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partTrue6 := (block true 65504 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G2Details.partTrue7 := (block true 65520 3 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P1S0G2True : TargetPiece regionSpec39.width (regionSpec39.cell 1 0 true) 63488 2040 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry39P0S2 : regionSpec39.fullGeometry 0 2 :=
  geo262144_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C11Details
end SourcePackedColumn39C11Details
open SourcePackedColumn39C11Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part0 := savedNatural (columnSegment39T0D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part1 := savedNatural (columnSegment39T512D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part2 := savedNatural (columnSegment39T1024D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part3 := savedNatural (columnSegment39T1536D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part4 := savedNatural (columnSegment39T2048D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part5 := savedNatural (columnSegment39T2560D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part6 := savedNatural (columnSegment39T3072D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part7 := savedNatural (columnSegment39T3584D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part8 := savedNatural (columnSegment39T4096D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part9 := savedNatural (columnSegment39T4608D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part10 := savedNatural (columnSegment39T5120D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part11 := savedNatural (columnSegment39T5632D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part12 := savedNatural (columnSegment39T6144D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part13 := savedNatural (columnSegment39T6656D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part14 := savedNatural (columnSegment39T7168D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part15 := savedNatural (columnSegment39T7680D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part16 := savedNatural (columnSegment39T8192D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part17 := savedNatural (columnSegment39T8704D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part18 := savedNatural (columnSegment39T9216D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part19 := savedNatural (columnSegment39T9728D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part20 := savedNatural (columnSegment39T10240D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part21 := savedNatural (columnSegment39T10752D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part22 := savedNatural (columnSegment39T11264D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part23 := savedNatural (columnSegment39T11776D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part24 := savedNatural (columnSegment39T12288D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part25 := savedNatural (columnSegment39T12800D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part26 := savedNatural (columnSegment39T13312D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part27 := savedNatural (columnSegment39T13824D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part28 := savedNatural (columnSegment39T14336D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part29 := savedNatural (columnSegment39T14848D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part30 := savedNatural (columnSegment39T15360D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part31 := savedNatural (columnSegment39T15872D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part32 := savedNatural (columnSegment39T16384D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.part33 := savedNatural (columnSegment39T16896D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.assembled : AtomColumn grid39 15 0 19 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C11Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A19 : AtomColumn grid39 15 0 19 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C14Details
end SourcePackedColumn39C14Details
open SourcePackedColumn39C14Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part0 := savedNatural (columnSegment39T0D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part1 := savedNatural (columnSegment39T512D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part2 := savedNatural (columnSegment39T1024D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part3 := savedNatural (columnSegment39T1536D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part4 := savedNatural (columnSegment39T2048D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part5 := savedNatural (columnSegment39T2560D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part6 := savedNatural (columnSegment39T3072D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part7 := savedNatural (columnSegment39T3584D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part8 := savedNatural (columnSegment39T4096D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part9 := savedNatural (columnSegment39T4608D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part10 := savedNatural (columnSegment39T5120D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part11 := savedNatural (columnSegment39T5632D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part12 := savedNatural (columnSegment39T6144D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part13 := savedNatural (columnSegment39T6656D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part14 := savedNatural (columnSegment39T7168D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part15 := savedNatural (columnSegment39T7680D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part16 := savedNatural (columnSegment39T8192D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part17 := savedNatural (columnSegment39T8704D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part18 := savedNatural (columnSegment39T9216D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part19 := savedNatural (columnSegment39T9728D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part20 := savedNatural (columnSegment39T10240D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part21 := savedNatural (columnSegment39T10752D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part22 := savedNatural (columnSegment39T11264D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part23 := savedNatural (columnSegment39T11776D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part24 := savedNatural (columnSegment39T12288D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part25 := savedNatural (columnSegment39T12800D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part26 := savedNatural (columnSegment39T13312D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part27 := savedNatural (columnSegment39T13824D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part28 := savedNatural (columnSegment39T14336D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part29 := savedNatural (columnSegment39T14848D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part30 := savedNatural (columnSegment39T15360D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part31 := savedNatural (columnSegment39T15872D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part32 := savedNatural (columnSegment39T16384D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.part33 := savedNatural (columnSegment39T16896D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.assembled : AtomColumn grid39 15 0 23 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C14Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A23 : AtomColumn grid39 15 0 23 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C15Details
end SourcePackedColumn39C15Details
open SourcePackedColumn39C15Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part0 := savedNatural (columnSegment39T0D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part1 := savedNatural (columnSegment39T512D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part2 := savedNatural (columnSegment39T1024D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part3 := savedNatural (columnSegment39T1536D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part4 := savedNatural (columnSegment39T2048D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part5 := savedNatural (columnSegment39T2560D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part6 := savedNatural (columnSegment39T3072D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part7 := savedNatural (columnSegment39T3584D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part8 := savedNatural (columnSegment39T4096D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part9 := savedNatural (columnSegment39T4608D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part10 := savedNatural (columnSegment39T5120D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part11 := savedNatural (columnSegment39T5632D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part12 := savedNatural (columnSegment39T6144D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part13 := savedNatural (columnSegment39T6656D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part14 := savedNatural (columnSegment39T7168D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part15 := savedNatural (columnSegment39T7680D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part16 := savedNatural (columnSegment39T8192D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part17 := savedNatural (columnSegment39T8704D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part18 := savedNatural (columnSegment39T9216D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part19 := savedNatural (columnSegment39T9728D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part20 := savedNatural (columnSegment39T10240D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part21 := savedNatural (columnSegment39T10752D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part22 := savedNatural (columnSegment39T11264D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part23 := savedNatural (columnSegment39T11776D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part24 := savedNatural (columnSegment39T12288D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part25 := savedNatural (columnSegment39T12800D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part26 := savedNatural (columnSegment39T13312D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part27 := savedNatural (columnSegment39T13824D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part28 := savedNatural (columnSegment39T14336D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part29 := savedNatural (columnSegment39T14848D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part30 := savedNatural (columnSegment39T15360D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part31 := savedNatural (columnSegment39T15872D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part32 := savedNatural (columnSegment39T16384D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.part33 := savedNatural (columnSegment39T16896D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.assembled : AtomColumn grid39 15 0 25 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C15Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A25 : AtomColumn grid39 15 0 25 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C16Details
end SourcePackedColumn39C16Details
open SourcePackedColumn39C16Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part0 := savedNatural (columnSegment39T0D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part1 := savedNatural (columnSegment39T512D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part2 := savedNatural (columnSegment39T1024D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part3 := savedNatural (columnSegment39T1536D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part4 := savedNatural (columnSegment39T2048D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part5 := savedNatural (columnSegment39T2560D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part6 := savedNatural (columnSegment39T3072D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part7 := savedNatural (columnSegment39T3584D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part8 := savedNatural (columnSegment39T4096D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part9 := savedNatural (columnSegment39T4608D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part10 := savedNatural (columnSegment39T5120D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part11 := savedNatural (columnSegment39T5632D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part12 := savedNatural (columnSegment39T6144D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part13 := savedNatural (columnSegment39T6656D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part14 := savedNatural (columnSegment39T7168D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part15 := savedNatural (columnSegment39T7680D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part16 := savedNatural (columnSegment39T8192D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part17 := savedNatural (columnSegment39T8704D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part18 := savedNatural (columnSegment39T9216D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part19 := savedNatural (columnSegment39T9728D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part20 := savedNatural (columnSegment39T10240D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part21 := savedNatural (columnSegment39T10752D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part22 := savedNatural (columnSegment39T11264D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part23 := savedNatural (columnSegment39T11776D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part24 := savedNatural (columnSegment39T12288D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part25 := savedNatural (columnSegment39T12800D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part26 := savedNatural (columnSegment39T13312D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part27 := savedNatural (columnSegment39T13824D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part28 := savedNatural (columnSegment39T14336D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part29 := savedNatural (columnSegment39T14848D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part30 := savedNatural (columnSegment39T15360D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part31 := savedNatural (columnSegment39T15872D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part32 := savedNatural (columnSegment39T16384D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.part33 := savedNatural (columnSegment39T16896D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.assembled : AtomColumn grid39 15 0 28 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C16Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A28 : AtomColumn grid39 15 0 28 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C17Details
end SourcePackedColumn39C17Details
open SourcePackedColumn39C17Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part0 := savedNatural (columnSegment39T0D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part1 := savedNatural (columnSegment39T512D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part2 := savedNatural (columnSegment39T1024D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part3 := savedNatural (columnSegment39T1536D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part4 := savedNatural (columnSegment39T2048D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part5 := savedNatural (columnSegment39T2560D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part6 := savedNatural (columnSegment39T3072D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part7 := savedNatural (columnSegment39T3584D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part8 := savedNatural (columnSegment39T4096D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part9 := savedNatural (columnSegment39T4608D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part10 := savedNatural (columnSegment39T5120D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part11 := savedNatural (columnSegment39T5632D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part12 := savedNatural (columnSegment39T6144D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part13 := savedNatural (columnSegment39T6656D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part14 := savedNatural (columnSegment39T7168D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part15 := savedNatural (columnSegment39T7680D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part16 := savedNatural (columnSegment39T8192D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part17 := savedNatural (columnSegment39T8704D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part18 := savedNatural (columnSegment39T9216D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part19 := savedNatural (columnSegment39T9728D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part20 := savedNatural (columnSegment39T10240D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part21 := savedNatural (columnSegment39T10752D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part22 := savedNatural (columnSegment39T11264D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part23 := savedNatural (columnSegment39T11776D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part24 := savedNatural (columnSegment39T12288D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part25 := savedNatural (columnSegment39T12800D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part26 := savedNatural (columnSegment39T13312D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part27 := savedNatural (columnSegment39T13824D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part28 := savedNatural (columnSegment39T14336D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part29 := savedNatural (columnSegment39T14848D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part30 := savedNatural (columnSegment39T15360D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part31 := savedNatural (columnSegment39T15872D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part32 := savedNatural (columnSegment39T16384D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.part33 := savedNatural (columnSegment39T16896D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.assembled : AtomColumn grid39 15 0 29 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C17Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A29 : AtomColumn grid39 15 0 29 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C18Details
end SourcePackedColumn39C18Details
open SourcePackedColumn39C18Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part0 := savedNatural (columnSegment39T0D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part1 := savedNatural (columnSegment39T512D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part2 := savedNatural (columnSegment39T1024D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part3 := savedNatural (columnSegment39T1536D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part4 := savedNatural (columnSegment39T2048D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part5 := savedNatural (columnSegment39T2560D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part6 := savedNatural (columnSegment39T3072D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part7 := savedNatural (columnSegment39T3584D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part8 := savedNatural (columnSegment39T4096D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part9 := savedNatural (columnSegment39T4608D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part10 := savedNatural (columnSegment39T5120D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part11 := savedNatural (columnSegment39T5632D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part12 := savedNatural (columnSegment39T6144D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part13 := savedNatural (columnSegment39T6656D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part14 := savedNatural (columnSegment39T7168D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part15 := savedNatural (columnSegment39T7680D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part16 := savedNatural (columnSegment39T8192D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part17 := savedNatural (columnSegment39T8704D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part18 := savedNatural (columnSegment39T9216D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part19 := savedNatural (columnSegment39T9728D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part20 := savedNatural (columnSegment39T10240D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part21 := savedNatural (columnSegment39T10752D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part22 := savedNatural (columnSegment39T11264D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part23 := savedNatural (columnSegment39T11776D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part24 := savedNatural (columnSegment39T12288D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part25 := savedNatural (columnSegment39T12800D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part26 := savedNatural (columnSegment39T13312D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part27 := savedNatural (columnSegment39T13824D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part28 := savedNatural (columnSegment39T14336D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part29 := savedNatural (columnSegment39T14848D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part30 := savedNatural (columnSegment39T15360D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part31 := savedNatural (columnSegment39T15872D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part32 := savedNatural (columnSegment39T16384D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.part33 := savedNatural (columnSegment39T16896D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.assembled : AtomColumn grid39 15 0 31 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C18Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A31 : AtomColumn grid39 15 0 31 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C19Details
end SourcePackedColumn39C19Details
open SourcePackedColumn39C19Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part0 := savedNatural (columnSegment39T0D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part1 := savedNatural (columnSegment39T512D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part2 := savedNatural (columnSegment39T1024D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part3 := savedNatural (columnSegment39T1536D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part4 := savedNatural (columnSegment39T2048D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part5 := savedNatural (columnSegment39T2560D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part6 := savedNatural (columnSegment39T3072D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part7 := savedNatural (columnSegment39T3584D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part8 := savedNatural (columnSegment39T4096D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part9 := savedNatural (columnSegment39T4608D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part10 := savedNatural (columnSegment39T5120D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part11 := savedNatural (columnSegment39T5632D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part12 := savedNatural (columnSegment39T6144D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part13 := savedNatural (columnSegment39T6656D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part14 := savedNatural (columnSegment39T7168D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part15 := savedNatural (columnSegment39T7680D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part16 := savedNatural (columnSegment39T8192D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part17 := savedNatural (columnSegment39T8704D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part18 := savedNatural (columnSegment39T9216D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part19 := savedNatural (columnSegment39T9728D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part20 := savedNatural (columnSegment39T10240D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part21 := savedNatural (columnSegment39T10752D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part22 := savedNatural (columnSegment39T11264D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part23 := savedNatural (columnSegment39T11776D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part24 := savedNatural (columnSegment39T12288D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part25 := savedNatural (columnSegment39T12800D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part26 := savedNatural (columnSegment39T13312D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part27 := savedNatural (columnSegment39T13824D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part28 := savedNatural (columnSegment39T14336D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part29 := savedNatural (columnSegment39T14848D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part30 := savedNatural (columnSegment39T15360D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part31 := savedNatural (columnSegment39T15872D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part32 := savedNatural (columnSegment39T16384D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.part33 := savedNatural (columnSegment39T16896D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.assembled : AtomColumn grid39 15 0 32 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C19Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A32 : AtomColumn grid39 15 0 32 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C20Details
end SourcePackedColumn39C20Details
open SourcePackedColumn39C20Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part0 := savedNatural (columnSegment39T0D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part1 := savedNatural (columnSegment39T512D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part2 := savedNatural (columnSegment39T1024D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part3 := savedNatural (columnSegment39T1536D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part4 := savedNatural (columnSegment39T2048D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part5 := savedNatural (columnSegment39T2560D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part6 := savedNatural (columnSegment39T3072D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part7 := savedNatural (columnSegment39T3584D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part8 := savedNatural (columnSegment39T4096D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part9 := savedNatural (columnSegment39T4608D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part10 := savedNatural (columnSegment39T5120D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part11 := savedNatural (columnSegment39T5632D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part12 := savedNatural (columnSegment39T6144D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part13 := savedNatural (columnSegment39T6656D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part14 := savedNatural (columnSegment39T7168D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part15 := savedNatural (columnSegment39T7680D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part16 := savedNatural (columnSegment39T8192D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part17 := savedNatural (columnSegment39T8704D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part18 := savedNatural (columnSegment39T9216D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part19 := savedNatural (columnSegment39T9728D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part20 := savedNatural (columnSegment39T10240D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part21 := savedNatural (columnSegment39T10752D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part22 := savedNatural (columnSegment39T11264D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part23 := savedNatural (columnSegment39T11776D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part24 := savedNatural (columnSegment39T12288D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part25 := savedNatural (columnSegment39T12800D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part26 := savedNatural (columnSegment39T13312D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part27 := savedNatural (columnSegment39T13824D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part28 := savedNatural (columnSegment39T14336D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part29 := savedNatural (columnSegment39T14848D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part30 := savedNatural (columnSegment39T15360D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part31 := savedNatural (columnSegment39T15872D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part32 := savedNatural (columnSegment39T16384D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.part33 := savedNatural (columnSegment39T16896D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.assembled : AtomColumn grid39 15 0 34 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C20Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A34 : AtomColumn grid39 15 0 34 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C22Details
end SourcePackedColumn39C22Details
open SourcePackedColumn39C22Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part0 := savedNatural (columnSegment39T0D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part1 := savedNatural (columnSegment39T512D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part2 := savedNatural (columnSegment39T1024D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part3 := savedNatural (columnSegment39T1536D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part4 := savedNatural (columnSegment39T2048D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part5 := savedNatural (columnSegment39T2560D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part6 := savedNatural (columnSegment39T3072D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part7 := savedNatural (columnSegment39T3584D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part8 := savedNatural (columnSegment39T4096D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part9 := savedNatural (columnSegment39T4608D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part10 := savedNatural (columnSegment39T5120D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part11 := savedNatural (columnSegment39T5632D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part12 := savedNatural (columnSegment39T6144D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part13 := savedNatural (columnSegment39T6656D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part14 := savedNatural (columnSegment39T7168D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part15 := savedNatural (columnSegment39T7680D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part16 := savedNatural (columnSegment39T8192D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part17 := savedNatural (columnSegment39T8704D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part18 := savedNatural (columnSegment39T9216D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part19 := savedNatural (columnSegment39T9728D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part20 := savedNatural (columnSegment39T10240D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part21 := savedNatural (columnSegment39T10752D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part22 := savedNatural (columnSegment39T11264D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part23 := savedNatural (columnSegment39T11776D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part24 := savedNatural (columnSegment39T12288D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part25 := savedNatural (columnSegment39T12800D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part26 := savedNatural (columnSegment39T13312D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part27 := savedNatural (columnSegment39T13824D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part28 := savedNatural (columnSegment39T14336D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part29 := savedNatural (columnSegment39T14848D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part30 := savedNatural (columnSegment39T15360D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part31 := savedNatural (columnSegment39T15872D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part32 := savedNatural (columnSegment39T16384D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.part33 := savedNatural (columnSegment39T16896D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.assembled : AtomColumn grid39 15 0 37 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C22Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A37 : AtomColumn grid39 15 0 37 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C23Details
end SourcePackedColumn39C23Details
open SourcePackedColumn39C23Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part0 := savedNatural (columnSegment39T0D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part1 := savedNatural (columnSegment39T512D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part2 := savedNatural (columnSegment39T1024D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part3 := savedNatural (columnSegment39T1536D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part4 := savedNatural (columnSegment39T2048D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part5 := savedNatural (columnSegment39T2560D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part6 := savedNatural (columnSegment39T3072D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part7 := savedNatural (columnSegment39T3584D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part8 := savedNatural (columnSegment39T4096D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part9 := savedNatural (columnSegment39T4608D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part10 := savedNatural (columnSegment39T5120D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part11 := savedNatural (columnSegment39T5632D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part12 := savedNatural (columnSegment39T6144D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part13 := savedNatural (columnSegment39T6656D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part14 := savedNatural (columnSegment39T7168D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part15 := savedNatural (columnSegment39T7680D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part16 := savedNatural (columnSegment39T8192D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part17 := savedNatural (columnSegment39T8704D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part18 := savedNatural (columnSegment39T9216D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part19 := savedNatural (columnSegment39T9728D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part20 := savedNatural (columnSegment39T10240D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part21 := savedNatural (columnSegment39T10752D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part22 := savedNatural (columnSegment39T11264D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part23 := savedNatural (columnSegment39T11776D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part24 := savedNatural (columnSegment39T12288D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part25 := savedNatural (columnSegment39T12800D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part26 := savedNatural (columnSegment39T13312D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part27 := savedNatural (columnSegment39T13824D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part28 := savedNatural (columnSegment39T14336D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part29 := savedNatural (columnSegment39T14848D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part30 := savedNatural (columnSegment39T15360D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part31 := savedNatural (columnSegment39T15872D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part32 := savedNatural (columnSegment39T16384D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.part33 := savedNatural (columnSegment39T16896D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.assembled : AtomColumn grid39 15 0 38 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C23Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A38 : AtomColumn grid39 15 0 38 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C4Details
end SourcePackedColumn39C4Details
open SourcePackedColumn39C4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part0 := savedNatural (columnSegment39T0D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part1 := savedNatural (columnSegment39T512D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part2 := savedNatural (columnSegment39T1024D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part3 := savedNatural (columnSegment39T1536D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part4 := savedNatural (columnSegment39T2048D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part5 := savedNatural (columnSegment39T2560D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part6 := savedNatural (columnSegment39T3072D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part7 := savedNatural (columnSegment39T3584D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part8 := savedNatural (columnSegment39T4096D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part9 := savedNatural (columnSegment39T4608D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part10 := savedNatural (columnSegment39T5120D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part11 := savedNatural (columnSegment39T5632D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part12 := savedNatural (columnSegment39T6144D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part13 := savedNatural (columnSegment39T6656D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part14 := savedNatural (columnSegment39T7168D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part15 := savedNatural (columnSegment39T7680D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part16 := savedNatural (columnSegment39T8192D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part17 := savedNatural (columnSegment39T8704D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part18 := savedNatural (columnSegment39T9216D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part19 := savedNatural (columnSegment39T9728D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part20 := savedNatural (columnSegment39T10240D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part21 := savedNatural (columnSegment39T10752D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part22 := savedNatural (columnSegment39T11264D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part23 := savedNatural (columnSegment39T11776D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part24 := savedNatural (columnSegment39T12288D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part25 := savedNatural (columnSegment39T12800D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part26 := savedNatural (columnSegment39T13312D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part27 := savedNatural (columnSegment39T13824D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part28 := savedNatural (columnSegment39T14336D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part29 := savedNatural (columnSegment39T14848D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part30 := savedNatural (columnSegment39T15360D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part31 := savedNatural (columnSegment39T15872D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part32 := savedNatural (columnSegment39T16384D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.part33 := savedNatural (columnSegment39T16896D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.assembled : AtomColumn grid39 15 0 7 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C4Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A7 : AtomColumn grid39 15 0 7 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C5Details
end SourcePackedColumn39C5Details
open SourcePackedColumn39C5Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part0 := savedNatural (columnSegment39T0D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part1 := savedNatural (columnSegment39T512D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part2 := savedNatural (columnSegment39T1024D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part3 := savedNatural (columnSegment39T1536D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part4 := savedNatural (columnSegment39T2048D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part5 := savedNatural (columnSegment39T2560D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part6 := savedNatural (columnSegment39T3072D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part7 := savedNatural (columnSegment39T3584D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part8 := savedNatural (columnSegment39T4096D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part9 := savedNatural (columnSegment39T4608D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part10 := savedNatural (columnSegment39T5120D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part11 := savedNatural (columnSegment39T5632D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part12 := savedNatural (columnSegment39T6144D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part13 := savedNatural (columnSegment39T6656D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part14 := savedNatural (columnSegment39T7168D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part15 := savedNatural (columnSegment39T7680D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part16 := savedNatural (columnSegment39T8192D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part17 := savedNatural (columnSegment39T8704D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part18 := savedNatural (columnSegment39T9216D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part19 := savedNatural (columnSegment39T9728D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part20 := savedNatural (columnSegment39T10240D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part21 := savedNatural (columnSegment39T10752D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part22 := savedNatural (columnSegment39T11264D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part23 := savedNatural (columnSegment39T11776D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part24 := savedNatural (columnSegment39T12288D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part25 := savedNatural (columnSegment39T12800D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part26 := savedNatural (columnSegment39T13312D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part27 := savedNatural (columnSegment39T13824D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part28 := savedNatural (columnSegment39T14336D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part29 := savedNatural (columnSegment39T14848D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part30 := savedNatural (columnSegment39T15360D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part31 := savedNatural (columnSegment39T15872D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part32 := savedNatural (columnSegment39T16384D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.part33 := savedNatural (columnSegment39T16896D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.assembled : AtomColumn grid39 15 0 8 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C5Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A8 : AtomColumn grid39 15 0 8 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C6Details
end SourcePackedColumn39C6Details
open SourcePackedColumn39C6Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part0 := savedNatural (columnSegment39T0D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part1 := savedNatural (columnSegment39T512D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part2 := savedNatural (columnSegment39T1024D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part3 := savedNatural (columnSegment39T1536D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part4 := savedNatural (columnSegment39T2048D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part5 := savedNatural (columnSegment39T2560D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part6 := savedNatural (columnSegment39T3072D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part7 := savedNatural (columnSegment39T3584D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part8 := savedNatural (columnSegment39T4096D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part9 := savedNatural (columnSegment39T4608D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part10 := savedNatural (columnSegment39T5120D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part11 := savedNatural (columnSegment39T5632D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part12 := savedNatural (columnSegment39T6144D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part13 := savedNatural (columnSegment39T6656D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part14 := savedNatural (columnSegment39T7168D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part15 := savedNatural (columnSegment39T7680D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part16 := savedNatural (columnSegment39T8192D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part17 := savedNatural (columnSegment39T8704D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part18 := savedNatural (columnSegment39T9216D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part19 := savedNatural (columnSegment39T9728D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part20 := savedNatural (columnSegment39T10240D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part21 := savedNatural (columnSegment39T10752D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part22 := savedNatural (columnSegment39T11264D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part23 := savedNatural (columnSegment39T11776D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part24 := savedNatural (columnSegment39T12288D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part25 := savedNatural (columnSegment39T12800D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part26 := savedNatural (columnSegment39T13312D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part27 := savedNatural (columnSegment39T13824D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part28 := savedNatural (columnSegment39T14336D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part29 := savedNatural (columnSegment39T14848D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part30 := savedNatural (columnSegment39T15360D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part31 := savedNatural (columnSegment39T15872D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part32 := savedNatural (columnSegment39T16384D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.part33 := savedNatural (columnSegment39T16896D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.assembled : AtomColumn grid39 15 0 10 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C6Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A10 : AtomColumn grid39 15 0 10 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C9Details
end SourcePackedColumn39C9Details
open SourcePackedColumn39C9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part0 := savedNatural (columnSegment39T0D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part1 := savedNatural (columnSegment39T512D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part2 := savedNatural (columnSegment39T1024D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part3 := savedNatural (columnSegment39T1536D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part4 := savedNatural (columnSegment39T2048D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part5 := savedNatural (columnSegment39T2560D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part6 := savedNatural (columnSegment39T3072D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part7 := savedNatural (columnSegment39T3584D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part8 := savedNatural (columnSegment39T4096D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part9 := savedNatural (columnSegment39T4608D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part10 := savedNatural (columnSegment39T5120D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part11 := savedNatural (columnSegment39T5632D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part12 := savedNatural (columnSegment39T6144D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part13 := savedNatural (columnSegment39T6656D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part14 := savedNatural (columnSegment39T7168D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part15 := savedNatural (columnSegment39T7680D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part16 := savedNatural (columnSegment39T8192D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part17 := savedNatural (columnSegment39T8704D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part18 := savedNatural (columnSegment39T9216D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part19 := savedNatural (columnSegment39T9728D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part20 := savedNatural (columnSegment39T10240D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part21 := savedNatural (columnSegment39T10752D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part22 := savedNatural (columnSegment39T11264D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part23 := savedNatural (columnSegment39T11776D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part24 := savedNatural (columnSegment39T12288D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part25 := savedNatural (columnSegment39T12800D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part26 := savedNatural (columnSegment39T13312D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part27 := savedNatural (columnSegment39T13824D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part28 := savedNatural (columnSegment39T14336D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part29 := savedNatural (columnSegment39T14848D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part30 := savedNatural (columnSegment39T15360D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part31 := savedNatural (columnSegment39T15872D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part32 := savedNatural (columnSegment39T16384D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.part33 := savedNatural (columnSegment39T16896D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.assembled : AtomColumn grid39 15 0 16 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C9Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A16 : AtomColumn grid39 15 0 16 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue51_2_1_false : {v : ℕ // v=phaseCover bandLayout262144 104 32 217 uniformTable51.slope uniformTable51.budget uniformTable51.offset 2 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters51_correct 2 1 false)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue51_2_1_true : {v : ℕ // v=phaseCover bandLayout262144 104 32 217 uniformTable51.slope uniformTable51.budget uniformTable51.offset 2 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters51_correct 2 1 true)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T15776 : AtomSource grid33 5 15776 :=
  storeProjection grid33 CommonBands.hb31552k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T15808 : AtomSource grid33 5 15808 :=
  storeProjection grid33 CommonBands.hb31616k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T15840 : AtomSource grid33 5 15840 :=
  storeProjection grid33 CommonBands.hb31680k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T15872 : AtomSource grid33 5 15872 :=
  storeProjection grid33 CommonBands.hb31744k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T15904 : AtomSource grid33 5 15904 :=
  storeProjection grid33 CommonBands.hb31808k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T15936 : AtomSource grid33 5 15936 :=
  storeProjection grid33 CommonBands.hb31872k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T15968 : AtomSource grid33 5 15968 :=
  storeProjection grid33 CommonBands.hb31936k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16000 : AtomSource grid33 5 16000 :=
  storeProjection grid33 CommonBands.hb32000k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16000 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T3584 : AtomSource grid33 6 3584 :=
  storeProjection grid33 CommonBands.hb7168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T3648 : AtomSource grid33 6 3648 :=
  storeProjection grid33 CommonBands.hb7296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T3712 : AtomSource grid33 6 3712 :=
  storeProjection grid33 CommonBands.hb7424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3712 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T3776 : AtomSource grid33 6 3776 :=
  storeProjection grid33 CommonBands.hb7552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T3840 : AtomSource grid33 6 3840 :=
  storeProjection grid33 CommonBands.hb7680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T3904 : AtomSource grid33 6 3904 :=
  storeProjection grid33 CommonBands.hb7808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T3968 : AtomSource grid33 6 3968 :=
  storeProjection grid33 CommonBands.hb7936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T4032 : AtomSource grid33 6 4032 :=
  storeProjection grid33 CommonBands.hb8064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4032 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry39P3S0 : regionSpec39.fullGeometry 3 0 :=
  geo262144_3_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceInlinePhase39P1S0Details
end SourceInlinePhase39P1S0Details
open SourceInlinePhase39P1S0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlinePhase39P1S0Details.allFalse : TargetPiece regionSpec39.width (regionSpec39.cell 1 0 false) 0 65528 :=
  (intervalBlock39P1S0G0False).join ((intervalBlock39P1S0G1False).join (intervalBlock39P1S0G2False))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inline39P1S0False : {v : ℕ // v=phaseCover regionSpec39.layout regionSpec39.width regionSpec39.phi regionSpec39.error regionSpec39.slope regionSpec39.budget regionSpec39.offset 1 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 0 false allFalse)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlinePhase39P1S0Details.allTrue : TargetPiece regionSpec39.width (regionSpec39.cell 1 0 true) 0 65528 :=
  (intervalBlock39P1S0G0True).join ((intervalBlock39P1S0G1True).join (intervalBlock39P1S0G2True))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inline39P1S0True : {v : ℕ // v=phaseCover regionSpec39.layout regionSpec39.width regionSpec39.phi regionSpec39.error regionSpec39.slope regionSpec39.budget regionSpec39.offset 1 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 0 true allTrue)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P0S2G1Details
end SourceIntervalBlock39P0S2G1Details
open SourceIntervalBlock39P0S2G1Details

private noncomputable def SourceIntervalBlock39P0S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec39.evaluateLocal 0 2 u regionGeometry39P0S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S2G1False : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S2G1True : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P0S2G3Details
end SourceIntervalBlock39P0S2G3Details
open SourceIntervalBlock39P0S2G3Details

private noncomputable def SourceIntervalBlock39P0S2G3Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec39.evaluateLocal 0 2 u regionGeometry39P0S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G3Details.partFalse0 := (block false 85312 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G3Details.partFalse1 := (block false 85344 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G3Details.partFalse2 := (block false 85360 1 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G3Details.partFalse3 := (block false 85362 0 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S2G3False : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 false) 85312 51 :=
  ((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G3Details.partTrue0 := (block true 85312 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G3Details.partTrue1 := (block true 85344 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G3Details.partTrue2 := (block true 85360 1 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P0S2G3Details.partTrue3 := (block true 85362 0 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P0S2G3True : TargetPiece regionSpec39.width (regionSpec39.cell 0 2 true) 85312 51 :=
  ((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourceSortedRow39D1Details
end SourceSortedRow39D1Details
open SourceSortedRow39D1Details

private noncomputable def SourceSortedRow39D1Details.columns : (a : ℕ) → Option (AtomColumn grid39 15 0 a)
  | 1 => some compactColumn39A1
  | 2 => some compactColumn39A2
  | 4 => some compactColumn39A4
  | 5 => some compactColumn39A5
  | 7 => some compactColumn39A7
  | 8 => some compactColumn39A8
  | 10 => some compactColumn39A10
  | 11 => some compactColumn39A11
  | 14 => some compactColumn39A14
  | 16 => some compactColumn39A16
  | 17 => some compactColumn39A17
  | 19 => some compactColumn39A19
  | 20 => some compactColumn39A20
  | 22 => some compactColumn39A22
  | 23 => some compactColumn39A23
  | 25 => some compactColumn39A25
  | 28 => some compactColumn39A28
  | 29 => some compactColumn39A29
  | 31 => some compactColumn39A31
  | 32 => some compactColumn39A32
  | 34 => some compactColumn39A34
  | 35 => some compactColumn39A35
  | 37 => some compactColumn39A37
  | 38 => some compactColumn39A38
  | _ => none

noncomputable def row39_1 : GridRow grid39 1 :=
  initialFromSource grid39 (sourceFromColumns columnSegment39T0D15 columns) (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue39_1_0_false : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 1 0 false} :=
  inline39P1S0False

noncomputable def phaseValue39_1_0_true : {v : ℕ // v=phaseCover bandLayout262144 104 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset 1 0 true} :=
  inline39P1S0True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint39D2 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic39.plan (26*gridSpan grid39 2) t row39_1.data row39_1.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T12 := savedNatural (cyclotomicPoint39D2 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T13 := savedNatural (cyclotomicPoint39D2 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T14 := savedNatural (cyclotomicPoint39D2 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T15 := savedNatural (cyclotomicPoint39D2 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T16 := savedNatural (cyclotomicPoint39D2 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T17 := savedNatural (cyclotomicPoint39D2 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T24 := savedNatural (cyclotomicPoint39D2 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T25 := savedNatural (cyclotomicPoint39D2 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T26 := savedNatural (cyclotomicPoint39D2 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T27 := savedNatural (cyclotomicPoint39D2 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T28 := savedNatural (cyclotomicPoint39D2 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T29 := savedNatural (cyclotomicPoint39D2 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T3 := savedNatural (cyclotomicPoint39D2 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T4 := savedNatural (cyclotomicPoint39D2 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T5 := savedNatural (cyclotomicPoint39D2 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T30 := savedNatural (cyclotomicPoint39D2 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T31 := savedNatural (cyclotomicPoint39D2 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T32 := savedNatural (cyclotomicPoint39D2 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T33 := savedNatural (cyclotomicPoint39D2 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T34 := savedNatural (cyclotomicPoint39D2 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T35 := savedNatural (cyclotomicPoint39D2 35)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T6 := savedNatural (cyclotomicPoint39D2 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T7 := savedNatural (cyclotomicPoint39D2 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T8 := savedNatural (cyclotomicPoint39D2 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T9 := savedNatural (cyclotomicPoint39D2 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T10 := savedNatural (cyclotomicPoint39D2 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D2T11 := savedNatural (cyclotomicPoint39D2 11)

end Goldbach.SmallCompositeAP.SortedRows
end

import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources23
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources29
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources30

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P2S0K1False :=
  binFromAdjacent9 savedRow9_1 (referenceScalar9 ⟨0,by decide⟩) (by decide) 5 0 2 0 0 0 false (by decide) (by decide) (by decide) binMoment9C5P0S0K1False (savedNatural (adjacentSample9 savedRow9_1 5 2 0 (refinedLayout9.firstBin 0 0+4*0) 0 false binMoment9C5P0S0K1False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P2S0K1True :=
  binFromAdjacent9 savedRow9_1 (referenceScalar9 ⟨0,by decide⟩) (by decide) 5 0 2 0 0 0 true (by decide) (by decide) (by decide) binMoment9C5P0S0K1True (savedNatural (adjacentSample9 savedRow9_1 5 2 0 (refinedLayout9.firstBin 0 0+4*0) 0 true binMoment9C5P0S0K1True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P2S0K2False :=
  binFromAdjacent9 savedRow9_2 (referenceScalar9 ⟨1,by decide⟩) (by decide) 5 0 2 0 0 0 false (by decide) (by decide) (by decide) binMoment9C5P0S0K2False (savedNatural (adjacentSample9 savedRow9_2 5 2 0 (refinedLayout9.firstBin 0 0+4*0) 0 false binMoment9C5P0S0K2False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P2S0K2True :=
  binFromAdjacent9 savedRow9_2 (referenceScalar9 ⟨1,by decide⟩) (by decide) 5 0 2 0 0 0 true (by decide) (by decide) (by decide) binMoment9C5P0S0K2True (savedNatural (adjacentSample9 savedRow9_2 5 2 0 (refinedLayout9.firstBin 0 0+4*0) 0 true binMoment9C5P0S0K2True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceGeometryTable262144P0S1Details
end SourceGeometryTable262144P0S1Details
open SourceGeometryTable262144P0S1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable262144P0S1Details.original : GeometryColumns 12 (fun i => phaseLower bandLayout262144 0 1 (0+i)) (fun i => phaseStop bandLayout262144 0 1 (0+i)) :=
  phaseGeometry _ phaseRoom262144 0 1 0 12 (by decide) edges262144_0_1.property (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable262144P0S1Details.numlower : {v : ℕ // v=original.lower} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable262144P0S1Details.numstop : {v : ℕ // v=original.stop} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable262144P0S1Details.numroot : {v : ℕ // v=original.root} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

noncomputable def geo262144_0_1 : GeometryColumns 12 (phaseLower bandLayout262144 0 1) (phaseStop bandLayout262144 0 1) := RegionSpec.atZero (original.memo numlower numstop numroot)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C1Details
end SourcePackedColumn49C1Details
open SourcePackedColumn49C1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part0 := savedNatural (columnSegment49T0D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part1 := savedNatural (columnSegment49T512D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part2 := savedNatural (columnSegment49T1024D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part3 := savedNatural (columnSegment49T1536D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part4 := savedNatural (columnSegment49T2048D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part5 := savedNatural (columnSegment49T2560D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part6 := savedNatural (columnSegment49T3072D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part7 := savedNatural (columnSegment49T3584D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part8 := savedNatural (columnSegment49T4096D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part9 := savedNatural (columnSegment49T4608D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part10 := savedNatural (columnSegment49T5120D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part11 := savedNatural (columnSegment49T5632D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part12 := savedNatural (columnSegment49T6144D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part13 := savedNatural (columnSegment49T6656D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part14 := savedNatural (columnSegment49T7168D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part15 := savedNatural (columnSegment49T7680D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part16 := savedNatural (columnSegment49T8192D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part17 := savedNatural (columnSegment49T8704D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part18 := savedNatural (columnSegment49T9216D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part19 := savedNatural (columnSegment49T9728D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part20 := savedNatural (columnSegment49T10240D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part21 := savedNatural (columnSegment49T10752D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part22 := savedNatural (columnSegment49T11264D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part23 := savedNatural (columnSegment49T11776D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part24 := savedNatural (columnSegment49T12288D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part25 := savedNatural (columnSegment49T12800D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part26 := savedNatural (columnSegment49T13312D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part27 := savedNatural (columnSegment49T13824D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part28 := savedNatural (columnSegment49T14336D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part29 := savedNatural (columnSegment49T14848D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part30 := savedNatural (columnSegment49T15360D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part31 := savedNatural (columnSegment49T15872D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part32 := savedNatural (columnSegment49T16384D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.part33 := savedNatural (columnSegment49T16896D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.assembled : AtomColumn grid49 15 0 2 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C1Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A2 : AtomColumn grid49 15 0 2 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C11Details
end SourcePackedColumn49C11Details
open SourcePackedColumn49C11Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part0 := savedNatural (columnSegment49T0D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part1 := savedNatural (columnSegment49T512D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part2 := savedNatural (columnSegment49T1024D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part3 := savedNatural (columnSegment49T1536D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part4 := savedNatural (columnSegment49T2048D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part5 := savedNatural (columnSegment49T2560D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part6 := savedNatural (columnSegment49T3072D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part7 := savedNatural (columnSegment49T3584D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part8 := savedNatural (columnSegment49T4096D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part9 := savedNatural (columnSegment49T4608D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part10 := savedNatural (columnSegment49T5120D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part11 := savedNatural (columnSegment49T5632D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part12 := savedNatural (columnSegment49T6144D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part13 := savedNatural (columnSegment49T6656D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part14 := savedNatural (columnSegment49T7168D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part15 := savedNatural (columnSegment49T7680D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part16 := savedNatural (columnSegment49T8192D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part17 := savedNatural (columnSegment49T8704D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part18 := savedNatural (columnSegment49T9216D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part19 := savedNatural (columnSegment49T9728D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part20 := savedNatural (columnSegment49T10240D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part21 := savedNatural (columnSegment49T10752D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part22 := savedNatural (columnSegment49T11264D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part23 := savedNatural (columnSegment49T11776D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part24 := savedNatural (columnSegment49T12288D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part25 := savedNatural (columnSegment49T12800D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part26 := savedNatural (columnSegment49T13312D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part27 := savedNatural (columnSegment49T13824D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part28 := savedNatural (columnSegment49T14336D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part29 := savedNatural (columnSegment49T14848D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part30 := savedNatural (columnSegment49T15360D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part31 := savedNatural (columnSegment49T15872D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part32 := savedNatural (columnSegment49T16384D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.part33 := savedNatural (columnSegment49T16896D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.assembled : AtomColumn grid49 15 0 13 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C11Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A13 : AtomColumn grid49 15 0 13 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C12Details
end SourcePackedColumn49C12Details
open SourcePackedColumn49C12Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part0 := savedNatural (columnSegment49T0D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part1 := savedNatural (columnSegment49T512D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part2 := savedNatural (columnSegment49T1024D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part3 := savedNatural (columnSegment49T1536D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part4 := savedNatural (columnSegment49T2048D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part5 := savedNatural (columnSegment49T2560D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part6 := savedNatural (columnSegment49T3072D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part7 := savedNatural (columnSegment49T3584D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part8 := savedNatural (columnSegment49T4096D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part9 := savedNatural (columnSegment49T4608D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part10 := savedNatural (columnSegment49T5120D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part11 := savedNatural (columnSegment49T5632D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part12 := savedNatural (columnSegment49T6144D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part13 := savedNatural (columnSegment49T6656D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part14 := savedNatural (columnSegment49T7168D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part15 := savedNatural (columnSegment49T7680D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part16 := savedNatural (columnSegment49T8192D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part17 := savedNatural (columnSegment49T8704D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part18 := savedNatural (columnSegment49T9216D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part19 := savedNatural (columnSegment49T9728D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part20 := savedNatural (columnSegment49T10240D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part21 := savedNatural (columnSegment49T10752D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part22 := savedNatural (columnSegment49T11264D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part23 := savedNatural (columnSegment49T11776D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part24 := savedNatural (columnSegment49T12288D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part25 := savedNatural (columnSegment49T12800D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part26 := savedNatural (columnSegment49T13312D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part27 := savedNatural (columnSegment49T13824D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part28 := savedNatural (columnSegment49T14336D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part29 := savedNatural (columnSegment49T14848D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part30 := savedNatural (columnSegment49T15360D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part31 := savedNatural (columnSegment49T15872D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part32 := savedNatural (columnSegment49T16384D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.part33 := savedNatural (columnSegment49T16896D9.data 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.assembled : AtomColumn grid49 15 0 15 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C12Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A15 : AtomColumn grid49 15 0 15 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C13Details
end SourcePackedColumn49C13Details
open SourcePackedColumn49C13Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part0 := savedNatural (columnSegment49T0D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part1 := savedNatural (columnSegment49T512D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part2 := savedNatural (columnSegment49T1024D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part3 := savedNatural (columnSegment49T1536D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part4 := savedNatural (columnSegment49T2048D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part5 := savedNatural (columnSegment49T2560D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part6 := savedNatural (columnSegment49T3072D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part7 := savedNatural (columnSegment49T3584D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part8 := savedNatural (columnSegment49T4096D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part9 := savedNatural (columnSegment49T4608D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part10 := savedNatural (columnSegment49T5120D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part11 := savedNatural (columnSegment49T5632D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part12 := savedNatural (columnSegment49T6144D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part13 := savedNatural (columnSegment49T6656D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part14 := savedNatural (columnSegment49T7168D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part15 := savedNatural (columnSegment49T7680D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part16 := savedNatural (columnSegment49T8192D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part17 := savedNatural (columnSegment49T8704D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part18 := savedNatural (columnSegment49T9216D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part19 := savedNatural (columnSegment49T9728D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part20 := savedNatural (columnSegment49T10240D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part21 := savedNatural (columnSegment49T10752D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part22 := savedNatural (columnSegment49T11264D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part23 := savedNatural (columnSegment49T11776D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part24 := savedNatural (columnSegment49T12288D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part25 := savedNatural (columnSegment49T12800D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part26 := savedNatural (columnSegment49T13312D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part27 := savedNatural (columnSegment49T13824D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part28 := savedNatural (columnSegment49T14336D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part29 := savedNatural (columnSegment49T14848D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part30 := savedNatural (columnSegment49T15360D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part31 := savedNatural (columnSegment49T15872D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part32 := savedNatural (columnSegment49T16384D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.part33 := savedNatural (columnSegment49T16896D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.assembled : AtomColumn grid49 15 0 16 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C13Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A16 : AtomColumn grid49 15 0 16 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C14Details
end SourcePackedColumn49C14Details
open SourcePackedColumn49C14Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part0 := savedNatural (columnSegment49T0D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part1 := savedNatural (columnSegment49T512D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part2 := savedNatural (columnSegment49T1024D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part3 := savedNatural (columnSegment49T1536D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part4 := savedNatural (columnSegment49T2048D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part5 := savedNatural (columnSegment49T2560D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part6 := savedNatural (columnSegment49T3072D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part7 := savedNatural (columnSegment49T3584D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part8 := savedNatural (columnSegment49T4096D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part9 := savedNatural (columnSegment49T4608D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part10 := savedNatural (columnSegment49T5120D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part11 := savedNatural (columnSegment49T5632D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part12 := savedNatural (columnSegment49T6144D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part13 := savedNatural (columnSegment49T6656D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part14 := savedNatural (columnSegment49T7168D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part15 := savedNatural (columnSegment49T7680D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part16 := savedNatural (columnSegment49T8192D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part17 := savedNatural (columnSegment49T8704D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part18 := savedNatural (columnSegment49T9216D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part19 := savedNatural (columnSegment49T9728D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part20 := savedNatural (columnSegment49T10240D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part21 := savedNatural (columnSegment49T10752D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part22 := savedNatural (columnSegment49T11264D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part23 := savedNatural (columnSegment49T11776D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part24 := savedNatural (columnSegment49T12288D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part25 := savedNatural (columnSegment49T12800D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part26 := savedNatural (columnSegment49T13312D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part27 := savedNatural (columnSegment49T13824D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part28 := savedNatural (columnSegment49T14336D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part29 := savedNatural (columnSegment49T14848D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part30 := savedNatural (columnSegment49T15360D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part31 := savedNatural (columnSegment49T15872D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part32 := savedNatural (columnSegment49T16384D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.part33 := savedNatural (columnSegment49T16896D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.assembled : AtomColumn grid49 15 0 17 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C14Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A17 : AtomColumn grid49 15 0 17 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C16Details
end SourcePackedColumn49C16Details
open SourcePackedColumn49C16Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part0 := savedNatural (columnSegment49T0D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part1 := savedNatural (columnSegment49T512D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part2 := savedNatural (columnSegment49T1024D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part3 := savedNatural (columnSegment49T1536D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part4 := savedNatural (columnSegment49T2048D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part5 := savedNatural (columnSegment49T2560D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part6 := savedNatural (columnSegment49T3072D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part7 := savedNatural (columnSegment49T3584D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part8 := savedNatural (columnSegment49T4096D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part9 := savedNatural (columnSegment49T4608D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part10 := savedNatural (columnSegment49T5120D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part11 := savedNatural (columnSegment49T5632D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part12 := savedNatural (columnSegment49T6144D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part13 := savedNatural (columnSegment49T6656D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part14 := savedNatural (columnSegment49T7168D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part15 := savedNatural (columnSegment49T7680D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part16 := savedNatural (columnSegment49T8192D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part17 := savedNatural (columnSegment49T8704D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part18 := savedNatural (columnSegment49T9216D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part19 := savedNatural (columnSegment49T9728D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part20 := savedNatural (columnSegment49T10240D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part21 := savedNatural (columnSegment49T10752D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part22 := savedNatural (columnSegment49T11264D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part23 := savedNatural (columnSegment49T11776D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part24 := savedNatural (columnSegment49T12288D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part25 := savedNatural (columnSegment49T12800D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part26 := savedNatural (columnSegment49T13312D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part27 := savedNatural (columnSegment49T13824D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part28 := savedNatural (columnSegment49T14336D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part29 := savedNatural (columnSegment49T14848D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part30 := savedNatural (columnSegment49T15360D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part31 := savedNatural (columnSegment49T15872D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part32 := savedNatural (columnSegment49T16384D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.part33 := savedNatural (columnSegment49T16896D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.assembled : AtomColumn grid49 15 0 19 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C16Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A19 : AtomColumn grid49 15 0 19 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C22Details
end SourcePackedColumn49C22Details
open SourcePackedColumn49C22Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part0 := savedNatural (columnSegment49T0D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part1 := savedNatural (columnSegment49T512D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part2 := savedNatural (columnSegment49T1024D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part3 := savedNatural (columnSegment49T1536D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part4 := savedNatural (columnSegment49T2048D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part5 := savedNatural (columnSegment49T2560D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part6 := savedNatural (columnSegment49T3072D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part7 := savedNatural (columnSegment49T3584D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part8 := savedNatural (columnSegment49T4096D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part9 := savedNatural (columnSegment49T4608D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part10 := savedNatural (columnSegment49T5120D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part11 := savedNatural (columnSegment49T5632D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part12 := savedNatural (columnSegment49T6144D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part13 := savedNatural (columnSegment49T6656D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part14 := savedNatural (columnSegment49T7168D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part15 := savedNatural (columnSegment49T7680D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part16 := savedNatural (columnSegment49T8192D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part17 := savedNatural (columnSegment49T8704D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part18 := savedNatural (columnSegment49T9216D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part19 := savedNatural (columnSegment49T9728D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part20 := savedNatural (columnSegment49T10240D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part21 := savedNatural (columnSegment49T10752D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part22 := savedNatural (columnSegment49T11264D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part23 := savedNatural (columnSegment49T11776D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part24 := savedNatural (columnSegment49T12288D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part25 := savedNatural (columnSegment49T12800D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part26 := savedNatural (columnSegment49T13312D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part27 := savedNatural (columnSegment49T13824D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part28 := savedNatural (columnSegment49T14336D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part29 := savedNatural (columnSegment49T14848D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part30 := savedNatural (columnSegment49T15360D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part31 := savedNatural (columnSegment49T15872D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part32 := savedNatural (columnSegment49T16384D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.part33 := savedNatural (columnSegment49T16896D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.assembled : AtomColumn grid49 15 0 26 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C22Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A26 : AtomColumn grid49 15 0 26 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C24Details
end SourcePackedColumn49C24Details
open SourcePackedColumn49C24Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part0 := savedNatural (columnSegment49T0D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part1 := savedNatural (columnSegment49T512D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part2 := savedNatural (columnSegment49T1024D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part3 := savedNatural (columnSegment49T1536D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part4 := savedNatural (columnSegment49T2048D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part5 := savedNatural (columnSegment49T2560D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part6 := savedNatural (columnSegment49T3072D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part7 := savedNatural (columnSegment49T3584D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part8 := savedNatural (columnSegment49T4096D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part9 := savedNatural (columnSegment49T4608D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part10 := savedNatural (columnSegment49T5120D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part11 := savedNatural (columnSegment49T5632D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part12 := savedNatural (columnSegment49T6144D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part13 := savedNatural (columnSegment49T6656D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part14 := savedNatural (columnSegment49T7168D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part15 := savedNatural (columnSegment49T7680D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part16 := savedNatural (columnSegment49T8192D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part17 := savedNatural (columnSegment49T8704D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part18 := savedNatural (columnSegment49T9216D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part19 := savedNatural (columnSegment49T9728D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part20 := savedNatural (columnSegment49T10240D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part21 := savedNatural (columnSegment49T10752D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part22 := savedNatural (columnSegment49T11264D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part23 := savedNatural (columnSegment49T11776D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part24 := savedNatural (columnSegment49T12288D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part25 := savedNatural (columnSegment49T12800D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part26 := savedNatural (columnSegment49T13312D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part27 := savedNatural (columnSegment49T13824D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part28 := savedNatural (columnSegment49T14336D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part29 := savedNatural (columnSegment49T14848D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part30 := savedNatural (columnSegment49T15360D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part31 := savedNatural (columnSegment49T15872D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part32 := savedNatural (columnSegment49T16384D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.part33 := savedNatural (columnSegment49T16896D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.assembled : AtomColumn grid49 15 0 29 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C24Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A29 : AtomColumn grid49 15 0 29 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C29Details
end SourcePackedColumn49C29Details
open SourcePackedColumn49C29Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part0 := savedNatural (columnSegment49T0D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part1 := savedNatural (columnSegment49T512D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part2 := savedNatural (columnSegment49T1024D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part3 := savedNatural (columnSegment49T1536D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part4 := savedNatural (columnSegment49T2048D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part5 := savedNatural (columnSegment49T2560D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part6 := savedNatural (columnSegment49T3072D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part7 := savedNatural (columnSegment49T3584D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part8 := savedNatural (columnSegment49T4096D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part9 := savedNatural (columnSegment49T4608D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part10 := savedNatural (columnSegment49T5120D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part11 := savedNatural (columnSegment49T5632D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part12 := savedNatural (columnSegment49T6144D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part13 := savedNatural (columnSegment49T6656D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part14 := savedNatural (columnSegment49T7168D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part15 := savedNatural (columnSegment49T7680D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part16 := savedNatural (columnSegment49T8192D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part17 := savedNatural (columnSegment49T8704D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part18 := savedNatural (columnSegment49T9216D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part19 := savedNatural (columnSegment49T9728D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part20 := savedNatural (columnSegment49T10240D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part21 := savedNatural (columnSegment49T10752D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part22 := savedNatural (columnSegment49T11264D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part23 := savedNatural (columnSegment49T11776D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part24 := savedNatural (columnSegment49T12288D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part25 := savedNatural (columnSegment49T12800D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part26 := savedNatural (columnSegment49T13312D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part27 := savedNatural (columnSegment49T13824D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part28 := savedNatural (columnSegment49T14336D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part29 := savedNatural (columnSegment49T14848D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part30 := savedNatural (columnSegment49T15360D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part31 := savedNatural (columnSegment49T15872D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part32 := savedNatural (columnSegment49T16384D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.part33 := savedNatural (columnSegment49T16896D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.assembled : AtomColumn grid49 15 0 34 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C29Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A34 : AtomColumn grid49 15 0 34 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C32Details
end SourcePackedColumn49C32Details
open SourcePackedColumn49C32Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part0 := savedNatural (columnSegment49T0D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part1 := savedNatural (columnSegment49T512D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part2 := savedNatural (columnSegment49T1024D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part3 := savedNatural (columnSegment49T1536D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part4 := savedNatural (columnSegment49T2048D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part5 := savedNatural (columnSegment49T2560D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part6 := savedNatural (columnSegment49T3072D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part7 := savedNatural (columnSegment49T3584D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part8 := savedNatural (columnSegment49T4096D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part9 := savedNatural (columnSegment49T4608D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part10 := savedNatural (columnSegment49T5120D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part11 := savedNatural (columnSegment49T5632D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part12 := savedNatural (columnSegment49T6144D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part13 := savedNatural (columnSegment49T6656D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part14 := savedNatural (columnSegment49T7168D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part15 := savedNatural (columnSegment49T7680D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part16 := savedNatural (columnSegment49T8192D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part17 := savedNatural (columnSegment49T8704D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part18 := savedNatural (columnSegment49T9216D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part19 := savedNatural (columnSegment49T9728D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part20 := savedNatural (columnSegment49T10240D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part21 := savedNatural (columnSegment49T10752D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part22 := savedNatural (columnSegment49T11264D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part23 := savedNatural (columnSegment49T11776D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part24 := savedNatural (columnSegment49T12288D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part25 := savedNatural (columnSegment49T12800D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part26 := savedNatural (columnSegment49T13312D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part27 := savedNatural (columnSegment49T13824D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part28 := savedNatural (columnSegment49T14336D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part29 := savedNatural (columnSegment49T14848D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part30 := savedNatural (columnSegment49T15360D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part31 := savedNatural (columnSegment49T15872D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part32 := savedNatural (columnSegment49T16384D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.part33 := savedNatural (columnSegment49T16896D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.assembled : AtomColumn grid49 15 0 38 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C32Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A38 : AtomColumn grid49 15 0 38 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C37Details
end SourcePackedColumn49C37Details
open SourcePackedColumn49C37Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part0 := savedNatural (columnSegment49T0D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part1 := savedNatural (columnSegment49T512D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part2 := savedNatural (columnSegment49T1024D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part3 := savedNatural (columnSegment49T1536D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part4 := savedNatural (columnSegment49T2048D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part5 := savedNatural (columnSegment49T2560D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part6 := savedNatural (columnSegment49T3072D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part7 := savedNatural (columnSegment49T3584D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part8 := savedNatural (columnSegment49T4096D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part9 := savedNatural (columnSegment49T4608D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part10 := savedNatural (columnSegment49T5120D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part11 := savedNatural (columnSegment49T5632D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part12 := savedNatural (columnSegment49T6144D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part13 := savedNatural (columnSegment49T6656D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part14 := savedNatural (columnSegment49T7168D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part15 := savedNatural (columnSegment49T7680D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part16 := savedNatural (columnSegment49T8192D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part17 := savedNatural (columnSegment49T8704D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part18 := savedNatural (columnSegment49T9216D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part19 := savedNatural (columnSegment49T9728D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part20 := savedNatural (columnSegment49T10240D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part21 := savedNatural (columnSegment49T10752D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part22 := savedNatural (columnSegment49T11264D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part23 := savedNatural (columnSegment49T11776D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part24 := savedNatural (columnSegment49T12288D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part25 := savedNatural (columnSegment49T12800D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part26 := savedNatural (columnSegment49T13312D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part27 := savedNatural (columnSegment49T13824D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part28 := savedNatural (columnSegment49T14336D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part29 := savedNatural (columnSegment49T14848D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part30 := savedNatural (columnSegment49T15360D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part31 := savedNatural (columnSegment49T15872D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part32 := savedNatural (columnSegment49T16384D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.part33 := savedNatural (columnSegment49T16896D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.assembled : AtomColumn grid49 15 0 44 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C37Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A44 : AtomColumn grid49 15 0 44 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C38Details
end SourcePackedColumn49C38Details
open SourcePackedColumn49C38Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part0 := savedNatural (columnSegment49T0D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part1 := savedNatural (columnSegment49T512D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part2 := savedNatural (columnSegment49T1024D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part3 := savedNatural (columnSegment49T1536D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part4 := savedNatural (columnSegment49T2048D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part5 := savedNatural (columnSegment49T2560D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part6 := savedNatural (columnSegment49T3072D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part7 := savedNatural (columnSegment49T3584D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part8 := savedNatural (columnSegment49T4096D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part9 := savedNatural (columnSegment49T4608D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part10 := savedNatural (columnSegment49T5120D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part11 := savedNatural (columnSegment49T5632D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part12 := savedNatural (columnSegment49T6144D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part13 := savedNatural (columnSegment49T6656D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part14 := savedNatural (columnSegment49T7168D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part15 := savedNatural (columnSegment49T7680D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part16 := savedNatural (columnSegment49T8192D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part17 := savedNatural (columnSegment49T8704D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part18 := savedNatural (columnSegment49T9216D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part19 := savedNatural (columnSegment49T9728D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part20 := savedNatural (columnSegment49T10240D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part21 := savedNatural (columnSegment49T10752D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part22 := savedNatural (columnSegment49T11264D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part23 := savedNatural (columnSegment49T11776D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part24 := savedNatural (columnSegment49T12288D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part25 := savedNatural (columnSegment49T12800D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part26 := savedNatural (columnSegment49T13312D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part27 := savedNatural (columnSegment49T13824D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part28 := savedNatural (columnSegment49T14336D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part29 := savedNatural (columnSegment49T14848D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part30 := savedNatural (columnSegment49T15360D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part31 := savedNatural (columnSegment49T15872D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part32 := savedNatural (columnSegment49T16384D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.part33 := savedNatural (columnSegment49T16896D9.data 45)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.assembled : AtomColumn grid49 15 0 45 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C38Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A45 : AtomColumn grid49 15 0 45 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C39Details
end SourcePackedColumn49C39Details
open SourcePackedColumn49C39Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part0 := savedNatural (columnSegment49T0D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part1 := savedNatural (columnSegment49T512D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part2 := savedNatural (columnSegment49T1024D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part3 := savedNatural (columnSegment49T1536D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part4 := savedNatural (columnSegment49T2048D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part5 := savedNatural (columnSegment49T2560D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part6 := savedNatural (columnSegment49T3072D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part7 := savedNatural (columnSegment49T3584D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part8 := savedNatural (columnSegment49T4096D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part9 := savedNatural (columnSegment49T4608D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part10 := savedNatural (columnSegment49T5120D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part11 := savedNatural (columnSegment49T5632D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part12 := savedNatural (columnSegment49T6144D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part13 := savedNatural (columnSegment49T6656D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part14 := savedNatural (columnSegment49T7168D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part15 := savedNatural (columnSegment49T7680D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part16 := savedNatural (columnSegment49T8192D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part17 := savedNatural (columnSegment49T8704D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part18 := savedNatural (columnSegment49T9216D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part19 := savedNatural (columnSegment49T9728D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part20 := savedNatural (columnSegment49T10240D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part21 := savedNatural (columnSegment49T10752D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part22 := savedNatural (columnSegment49T11264D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part23 := savedNatural (columnSegment49T11776D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part24 := savedNatural (columnSegment49T12288D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part25 := savedNatural (columnSegment49T12800D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part26 := savedNatural (columnSegment49T13312D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part27 := savedNatural (columnSegment49T13824D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part28 := savedNatural (columnSegment49T14336D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part29 := savedNatural (columnSegment49T14848D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part30 := savedNatural (columnSegment49T15360D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part31 := savedNatural (columnSegment49T15872D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part32 := savedNatural (columnSegment49T16384D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.part33 := savedNatural (columnSegment49T16896D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.assembled : AtomColumn grid49 15 0 46 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C39Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A46 : AtomColumn grid49 15 0 46 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C4Details
end SourcePackedColumn49C4Details
open SourcePackedColumn49C4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part0 := savedNatural (columnSegment49T0D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part1 := savedNatural (columnSegment49T512D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part2 := savedNatural (columnSegment49T1024D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part3 := savedNatural (columnSegment49T1536D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part4 := savedNatural (columnSegment49T2048D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part5 := savedNatural (columnSegment49T2560D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part6 := savedNatural (columnSegment49T3072D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part7 := savedNatural (columnSegment49T3584D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part8 := savedNatural (columnSegment49T4096D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part9 := savedNatural (columnSegment49T4608D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part10 := savedNatural (columnSegment49T5120D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part11 := savedNatural (columnSegment49T5632D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part12 := savedNatural (columnSegment49T6144D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part13 := savedNatural (columnSegment49T6656D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part14 := savedNatural (columnSegment49T7168D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part15 := savedNatural (columnSegment49T7680D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part16 := savedNatural (columnSegment49T8192D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part17 := savedNatural (columnSegment49T8704D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part18 := savedNatural (columnSegment49T9216D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part19 := savedNatural (columnSegment49T9728D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part20 := savedNatural (columnSegment49T10240D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part21 := savedNatural (columnSegment49T10752D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part22 := savedNatural (columnSegment49T11264D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part23 := savedNatural (columnSegment49T11776D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part24 := savedNatural (columnSegment49T12288D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part25 := savedNatural (columnSegment49T12800D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part26 := savedNatural (columnSegment49T13312D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part27 := savedNatural (columnSegment49T13824D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part28 := savedNatural (columnSegment49T14336D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part29 := savedNatural (columnSegment49T14848D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part30 := savedNatural (columnSegment49T15360D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part31 := savedNatural (columnSegment49T15872D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part32 := savedNatural (columnSegment49T16384D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.part33 := savedNatural (columnSegment49T16896D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.assembled : AtomColumn grid49 15 0 5 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C4Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A5 : AtomColumn grid49 15 0 5 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C40Details
end SourcePackedColumn49C40Details
open SourcePackedColumn49C40Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part0 := savedNatural (columnSegment49T0D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part1 := savedNatural (columnSegment49T512D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part2 := savedNatural (columnSegment49T1024D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part3 := savedNatural (columnSegment49T1536D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part4 := savedNatural (columnSegment49T2048D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part5 := savedNatural (columnSegment49T2560D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part6 := savedNatural (columnSegment49T3072D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part7 := savedNatural (columnSegment49T3584D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part8 := savedNatural (columnSegment49T4096D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part9 := savedNatural (columnSegment49T4608D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part10 := savedNatural (columnSegment49T5120D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part11 := savedNatural (columnSegment49T5632D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part12 := savedNatural (columnSegment49T6144D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part13 := savedNatural (columnSegment49T6656D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part14 := savedNatural (columnSegment49T7168D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part15 := savedNatural (columnSegment49T7680D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part16 := savedNatural (columnSegment49T8192D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part17 := savedNatural (columnSegment49T8704D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part18 := savedNatural (columnSegment49T9216D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part19 := savedNatural (columnSegment49T9728D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part20 := savedNatural (columnSegment49T10240D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part21 := savedNatural (columnSegment49T10752D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part22 := savedNatural (columnSegment49T11264D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part23 := savedNatural (columnSegment49T11776D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part24 := savedNatural (columnSegment49T12288D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part25 := savedNatural (columnSegment49T12800D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part26 := savedNatural (columnSegment49T13312D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part27 := savedNatural (columnSegment49T13824D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part28 := savedNatural (columnSegment49T14336D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part29 := savedNatural (columnSegment49T14848D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part30 := savedNatural (columnSegment49T15360D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part31 := savedNatural (columnSegment49T15872D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part32 := savedNatural (columnSegment49T16384D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.part33 := savedNatural (columnSegment49T16896D9.data 47)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.assembled : AtomColumn grid49 15 0 47 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C40Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A47 : AtomColumn grid49 15 0 47 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C6Details
end SourcePackedColumn49C6Details
open SourcePackedColumn49C6Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part0 := savedNatural (columnSegment49T0D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part1 := savedNatural (columnSegment49T512D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part2 := savedNatural (columnSegment49T1024D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part3 := savedNatural (columnSegment49T1536D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part4 := savedNatural (columnSegment49T2048D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part5 := savedNatural (columnSegment49T2560D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part6 := savedNatural (columnSegment49T3072D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part7 := savedNatural (columnSegment49T3584D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part8 := savedNatural (columnSegment49T4096D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part9 := savedNatural (columnSegment49T4608D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part10 := savedNatural (columnSegment49T5120D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part11 := savedNatural (columnSegment49T5632D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part12 := savedNatural (columnSegment49T6144D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part13 := savedNatural (columnSegment49T6656D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part14 := savedNatural (columnSegment49T7168D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part15 := savedNatural (columnSegment49T7680D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part16 := savedNatural (columnSegment49T8192D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part17 := savedNatural (columnSegment49T8704D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part18 := savedNatural (columnSegment49T9216D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part19 := savedNatural (columnSegment49T9728D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part20 := savedNatural (columnSegment49T10240D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part21 := savedNatural (columnSegment49T10752D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part22 := savedNatural (columnSegment49T11264D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part23 := savedNatural (columnSegment49T11776D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part24 := savedNatural (columnSegment49T12288D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part25 := savedNatural (columnSegment49T12800D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part26 := savedNatural (columnSegment49T13312D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part27 := savedNatural (columnSegment49T13824D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part28 := savedNatural (columnSegment49T14336D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part29 := savedNatural (columnSegment49T14848D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part30 := savedNatural (columnSegment49T15360D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part31 := savedNatural (columnSegment49T15872D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part32 := savedNatural (columnSegment49T16384D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.part33 := savedNatural (columnSegment49T16896D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.assembled : AtomColumn grid49 15 0 8 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C6Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A8 : AtomColumn grid49 15 0 8 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C9Details
end SourcePackedColumn49C9Details
open SourcePackedColumn49C9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part0 := savedNatural (columnSegment49T0D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part1 := savedNatural (columnSegment49T512D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part2 := savedNatural (columnSegment49T1024D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part3 := savedNatural (columnSegment49T1536D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part4 := savedNatural (columnSegment49T2048D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part5 := savedNatural (columnSegment49T2560D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part6 := savedNatural (columnSegment49T3072D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part7 := savedNatural (columnSegment49T3584D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part8 := savedNatural (columnSegment49T4096D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part9 := savedNatural (columnSegment49T4608D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part10 := savedNatural (columnSegment49T5120D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part11 := savedNatural (columnSegment49T5632D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part12 := savedNatural (columnSegment49T6144D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part13 := savedNatural (columnSegment49T6656D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part14 := savedNatural (columnSegment49T7168D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part15 := savedNatural (columnSegment49T7680D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part16 := savedNatural (columnSegment49T8192D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part17 := savedNatural (columnSegment49T8704D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part18 := savedNatural (columnSegment49T9216D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part19 := savedNatural (columnSegment49T9728D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part20 := savedNatural (columnSegment49T10240D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part21 := savedNatural (columnSegment49T10752D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part22 := savedNatural (columnSegment49T11264D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part23 := savedNatural (columnSegment49T11776D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part24 := savedNatural (columnSegment49T12288D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part25 := savedNatural (columnSegment49T12800D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part26 := savedNatural (columnSegment49T13312D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part27 := savedNatural (columnSegment49T13824D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part28 := savedNatural (columnSegment49T14336D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part29 := savedNatural (columnSegment49T14848D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part30 := savedNatural (columnSegment49T15360D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part31 := savedNatural (columnSegment49T15872D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part32 := savedNatural (columnSegment49T16384D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.part33 := savedNatural (columnSegment49T16896D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.assembled : AtomColumn grid49 15 0 11 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C9Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A11 : AtomColumn grid49 15 0 11 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate28Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 28 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 28 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate28 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 28 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 28 i.val) [ZMOD product] := certificate28Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate29Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 29 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 29 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate29 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 29 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 29 i.val) [ZMOD product] := certificate29Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate30Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 30 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 30 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate30 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 30 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 30 i.val) [ZMOD product] := certificate30Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate31Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 31 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 31 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate31 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 31 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 31 i.val) [ZMOD product] := certificate31Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate4Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 4 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 4 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate4 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 4 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 4 i.val) [ZMOD product] := certificate4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate5Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 5 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 5 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate5 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 5 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 5 i.val) [ZMOD product] := certificate5Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate6Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 6 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 6 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate6 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 6 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 6 i.val) [ZMOD product] := certificate6Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate7Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 7 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 7 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate7 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 7 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 7 i.val) [ZMOD product] := certificate7Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
end

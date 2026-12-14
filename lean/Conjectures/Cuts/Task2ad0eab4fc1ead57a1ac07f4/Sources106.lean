import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources119
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources122
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources15
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources22

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P0S2G14 : TargetPiece 96 (edgeSequence bandLayout1048576 0 2) 229376 16384 :=
  (compactConsecutiveSlice bandLayout1048576 0 2 229376 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1741
    | 1 => savedPage _ _ _ fourValue1048576D12J1742
    | 2 => savedPage _ _ _ fourValue1048576D12J1743
    | 3 => savedPage _ _ _ fourValue1048576D12J1744
    | 4 => savedPage _ _ _ fourValue1048576D12J1745
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P0S2G3 : TargetPiece 96 (edgeSequence bandLayout1048576 0 2) 49152 16384 :=
  (compactConsecutiveSlice bandLayout1048576 0 2 49152 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1697
    | 1 => savedPage _ _ _ fourValue1048576D12J1698
    | 2 => savedPage _ _ _ fourValue1048576D12J1699
    | 3 => savedPage _ _ _ fourValue1048576D12J1700
    | 4 => savedPage _ _ _ fourValue1048576D12J1701
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P0S2G6 : TargetPiece 96 (edgeSequence bandLayout1048576 0 2) 98304 16384 :=
  (compactConsecutiveSlice bandLayout1048576 0 2 98304 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1709
    | 1 => savedPage _ _ _ fourValue1048576D12J1710
    | 2 => savedPage _ _ _ fourValue1048576D12J1711
    | 3 => savedPage _ _ _ fourValue1048576D12J1712
    | 4 => savedPage _ _ _ fourValue1048576D12J1713
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P1S0G2 : TargetPiece 96 (edgeSequence bandLayout1048576 1 0) 32768 16384 :=
  (compactConsecutiveSlice bandLayout1048576 1 0 32768 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1629
    | 1 => savedPage _ _ _ fourValue1048576D12J1630
    | 2 => savedPage _ _ _ fourValue1048576D12J1631
    | 3 => savedPage _ _ _ fourValue1048576D12J1632
    | 4 => savedPage _ _ _ fourValue1048576D12J1633
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P3S0G9 : TargetPiece 96 (edgeSequence bandLayout1048576 3 0) 147456 16384 :=
  (compactConsecutiveSlice bandLayout1048576 3 0 147456 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1657
    | 1 => savedPage _ _ _ fourValue1048576D12J1658
    | 2 => savedPage _ _ _ fourValue1048576D12J1659
    | 3 => savedPage _ _ _ fourValue1048576D12J1660
    | 4 => savedPage _ _ _ fourValue1048576D12J1661
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages101Details
end SourceFineAtomPages101Details
open SourceFineAtomPages101Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 10563040)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10563040)) edges0.val (fineLast 6 10563040))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.band0 := storeFineBlock 6 10563040 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 10579424)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10579424)) edges1.val (fineLast 6 10579424))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.band1 := storeFineBlock 6 10579424 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 10595808)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10595808)) edges2.val (fineLast 6 10595808))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.band2 := storeFineBlock 6 10595808 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 10612192)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10612192)) edges3.val (fineLast 6 10612192))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.band3 := storeFineBlock 6 10612192 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages101Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P101 : AtomPage9 101 := finePage9 101 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P101 : GridPage atomGrid15 101 := finePage15 101 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages103Details
end SourceFineAtomPages103Details
open SourceFineAtomPages103Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 10694112)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10694112)) edges0.val (fineLast 6 10694112))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.band0 := storeFineBlock 6 10694112 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 10710496)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10710496)) edges1.val (fineLast 6 10710496))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.band1 := storeFineBlock 6 10710496 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 10726880)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10726880)) edges2.val (fineLast 6 10726880))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.band2 := storeFineBlock 6 10726880 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 10743264)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10743264)) edges3.val (fineLast 6 10743264))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.band3 := storeFineBlock 6 10743264 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages103Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P103 : AtomPage9 103 := finePage9 103 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P103 : GridPage atomGrid15 103 := finePage15 103 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages105Details
end SourceFineAtomPages105Details
open SourceFineAtomPages105Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 10825184)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10825184)) edges0.val (fineLast 6 10825184))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.band0 := storeFineBlock 6 10825184 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 10841568)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10841568)) edges1.val (fineLast 6 10841568))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.band1 := storeFineBlock 6 10841568 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 10857952)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10857952)) edges2.val (fineLast 6 10857952))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.band2 := storeFineBlock 6 10857952 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 10874336)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10874336)) edges3.val (fineLast 6 10874336))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.band3 := storeFineBlock 6 10874336 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages105Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P105 : AtomPage9 105 := finePage9 105 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P105 : GridPage atomGrid15 105 := finePage15 105 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages108Details
end SourceFineAtomPages108Details
open SourceFineAtomPages108Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 11021792)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11021792)) edges0.val (fineLast 6 11021792))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.band0 := storeFineBlock 6 11021792 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 11038176)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11038176)) edges1.val (fineLast 6 11038176))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.band1 := storeFineBlock 6 11038176 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 11054560)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11054560)) edges2.val (fineLast 6 11054560))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.band2 := storeFineBlock 6 11054560 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 11070944)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11070944)) edges3.val (fineLast 6 11070944))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.band3 := storeFineBlock 6 11070944 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages108Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P108 : AtomPage9 108 := finePage9 108 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P108 : GridPage atomGrid15 108 := finePage15 108 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages121Details
end SourceFineAtomPages121Details
open SourceFineAtomPages121Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 11873760)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11873760)) edges0.val (fineLast 6 11873760))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.band0 := storeFineBlock 6 11873760 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 11890144)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11890144)) edges1.val (fineLast 6 11890144))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.band1 := storeFineBlock 6 11890144 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 11906528)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11906528)) edges2.val (fineLast 6 11906528))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.band2 := storeFineBlock 6 11906528 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 11922912)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11922912)) edges3.val (fineLast 6 11922912))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.band3 := storeFineBlock 6 11922912 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages121Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P121 : AtomPage9 121 := finePage9 121 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P121 : GridPage atomGrid15 121 := finePage15 121 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages144Details
end SourceFineAtomPages144Details
open SourceFineAtomPages144Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 13381088)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13381088)) edges0.val (fineLast 6 13381088))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.band0 := storeFineBlock 6 13381088 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 13397472)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13397472)) edges1.val (fineLast 6 13397472))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.band1 := storeFineBlock 6 13397472 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 13413856)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13413856)) edges2.val (fineLast 6 13413856))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.band2 := storeFineBlock 6 13413856 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 13430240)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13430240)) edges3.val (fineLast 6 13430240))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.band3 := storeFineBlock 6 13430240 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages144Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P144 : AtomPage9 144 := finePage9 144 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P144 : GridPage atomGrid15 144 := finePage15 144 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages15Details
end SourceFineAtomPages15Details
open SourceFineAtomPages15Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 4926944)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4926944)) edges0.val (fineLast 6 4926944))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.band0 := storeFineBlock 6 4926944 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 4943328)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4943328)) edges1.val (fineLast 6 4943328))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.band1 := storeFineBlock 6 4943328 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 4959712)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4959712)) edges2.val (fineLast 6 4959712))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.band2 := storeFineBlock 6 4959712 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 4976096)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4976096)) edges3.val (fineLast 6 4976096))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.band3 := storeFineBlock 6 4976096 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages15Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P15 : AtomPage9 15 := finePage9 15 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P15 : GridPage atomGrid15 15 := finePage15 15 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages152Details
end SourceFineAtomPages152Details
open SourceFineAtomPages152Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 13905376)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13905376)) edges0.val (fineLast 6 13905376))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.band0 := storeFineBlock 6 13905376 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 13921760)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13921760)) edges1.val (fineLast 6 13921760))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.band1 := storeFineBlock 6 13921760 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 13938144)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13938144)) edges2.val (fineLast 6 13938144))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.band2 := storeFineBlock 6 13938144 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 13954528)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13954528)) edges3.val (fineLast 6 13954528))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.band3 := storeFineBlock 6 13954528 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages152Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P152 : AtomPage9 152 := finePage9 152 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P152 : GridPage atomGrid15 152 := finePage15 152 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages157Details
end SourceFineAtomPages157Details
open SourceFineAtomPages157Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 14233056)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14233056)) edges0.val (fineLast 6 14233056))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.band0 := storeFineBlock 6 14233056 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 14249440)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14249440)) edges1.val (fineLast 6 14249440))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.band1 := storeFineBlock 6 14249440 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 14265824)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14265824)) edges2.val (fineLast 6 14265824))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.band2 := storeFineBlock 6 14265824 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 14282208)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14282208)) edges3.val (fineLast 6 14282208))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.band3 := storeFineBlock 6 14282208 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages157Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P157 : AtomPage9 157 := finePage9 157 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P157 : GridPage atomGrid15 157 := finePage15 157 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages168Details
end SourceFineAtomPages168Details
open SourceFineAtomPages168Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 14953952)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14953952)) edges0.val (fineLast 6 14953952))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.band0 := storeFineBlock 6 14953952 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 14970336)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14970336)) edges1.val (fineLast 6 14970336))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.band1 := storeFineBlock 6 14970336 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 14986720)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14986720)) edges2.val (fineLast 6 14986720))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.band2 := storeFineBlock 6 14986720 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 15003104)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15003104)) edges3.val (fineLast 6 15003104))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.band3 := storeFineBlock 6 15003104 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages168Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P168 : AtomPage9 168 := finePage9 168 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P168 : GridPage atomGrid15 168 := finePage15 168 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages236Details
end SourceFineAtomPages236Details
open SourceFineAtomPages236Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.edges0 := savedNatural (fineEdgePacket micro1048576 5 19410400)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.flags0 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19410400)) edges0.val (fineLast 5 19410400))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.band0 := storeFineBlock 5 19410400 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.edges1 := savedNatural (fineEdgePacket micro1048576 5 19418592)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.flags1 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19418592)) edges1.val (fineLast 5 19418592))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.band1 := storeFineBlock 5 19418592 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.edges2 := savedNatural (fineEdgePacket micro1048576 5 19426784)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.flags2 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19426784)) edges2.val (fineLast 5 19426784))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.band2 := storeFineBlock 5 19426784 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.edges3 := savedNatural (fineEdgePacket micro1048576 5 19434976)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.flags3 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19434976)) edges3.val (fineLast 5 19434976))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.band3 := storeFineBlock 5 19434976 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.edges4 := savedNatural (fineEdgePacket micro1048576 5 19443168)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.flags4 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19443168)) edges4.val (fineLast 5 19443168))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.band4 := storeFineBlock 5 19443168 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.edges5 := savedNatural (fineEdgePacket micro1048576 5 19451360)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.flags5 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19451360)) edges5.val (fineLast 5 19451360))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.band5 := storeFineBlock 5 19451360 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.edges6 := savedNatural (fineEdgePacket micro1048576 5 19459552)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.flags6 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19459552)) edges6.val (fineLast 5 19459552))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.band6 := storeFineBlock 5 19459552 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.edges7 := savedNatural (fineEdgePacket micro1048576 5 19467744)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.flags7 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19467744)) edges7.val (fineLast 5 19467744))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.band7 := storeFineBlock 5 19467744 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages236Details.words15K7 := storedFineWords 15 band7

noncomputable def fineVerified9P236 : AtomPage9 236 := finePage9 236 (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7)))

noncomputable def fineVerified15P236 : GridPage atomGrid15 236 := finePage15 236 (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7)))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages247Details
end SourceFineAtomPages247Details
open SourceFineAtomPages247Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.edges0 := savedNatural (fineEdgePacket micro1048576 5 20131296)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.flags0 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20131296)) edges0.val (fineLast 5 20131296))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.band0 := storeFineBlock 5 20131296 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.edges1 := savedNatural (fineEdgePacket micro1048576 5 20139488)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.flags1 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20139488)) edges1.val (fineLast 5 20139488))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.band1 := storeFineBlock 5 20139488 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.edges2 := savedNatural (fineEdgePacket micro1048576 5 20147680)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.flags2 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20147680)) edges2.val (fineLast 5 20147680))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.band2 := storeFineBlock 5 20147680 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.edges3 := savedNatural (fineEdgePacket micro1048576 5 20155872)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.flags3 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20155872)) edges3.val (fineLast 5 20155872))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.band3 := storeFineBlock 5 20155872 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.edges4 := savedNatural (fineEdgePacket micro1048576 5 20164064)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.flags4 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20164064)) edges4.val (fineLast 5 20164064))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.band4 := storeFineBlock 5 20164064 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.edges5 := savedNatural (fineEdgePacket micro1048576 5 20172256)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.flags5 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20172256)) edges5.val (fineLast 5 20172256))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.band5 := storeFineBlock 5 20172256 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.edges6 := savedNatural (fineEdgePacket micro1048576 5 20180448)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.flags6 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20180448)) edges6.val (fineLast 5 20180448))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.band6 := storeFineBlock 5 20180448 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.edges7 := savedNatural (fineEdgePacket micro1048576 5 20188640)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.flags7 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20188640)) edges7.val (fineLast 5 20188640))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.band7 := storeFineBlock 5 20188640 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages247Details.words15K7 := storedFineWords 15 band7

noncomputable def fineVerified9P247 : AtomPage9 247 := finePage9 247 (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7)))

noncomputable def fineVerified15P247 : GridPage atomGrid15 247 := finePage15 247 (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7)))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages252Details
end SourceFineAtomPages252Details
open SourceFineAtomPages252Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges0 := savedNatural (fineEdgePacket micro1048576 4 20458976)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags0 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20458976)) edges0.val (fineLast 4 20458976))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band0 := storeFineBlock 4 20458976 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges1 := savedNatural (fineEdgePacket micro1048576 4 20463072)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags1 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20463072)) edges1.val (fineLast 4 20463072))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band1 := storeFineBlock 4 20463072 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges2 := savedNatural (fineEdgePacket micro1048576 4 20467168)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags2 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20467168)) edges2.val (fineLast 4 20467168))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band2 := storeFineBlock 4 20467168 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges3 := savedNatural (fineEdgePacket micro1048576 4 20471264)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags3 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20471264)) edges3.val (fineLast 4 20471264))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band3 := storeFineBlock 4 20471264 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges4 := savedNatural (fineEdgePacket micro1048576 4 20475360)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags4 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20475360)) edges4.val (fineLast 4 20475360))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band4 := storeFineBlock 4 20475360 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges5 := savedNatural (fineEdgePacket micro1048576 4 20479456)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags5 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20479456)) edges5.val (fineLast 4 20479456))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band5 := storeFineBlock 4 20479456 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges6 := savedNatural (fineEdgePacket micro1048576 4 20483552)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags6 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20483552)) edges6.val (fineLast 4 20483552))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band6 := storeFineBlock 4 20483552 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges7 := savedNatural (fineEdgePacket micro1048576 4 20487648)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags7 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20487648)) edges7.val (fineLast 4 20487648))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band7 := storeFineBlock 4 20487648 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K7 := storedFineWords 15 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges8 := savedNatural (fineEdgePacket micro1048576 4 20491744)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags8 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20491744)) edges8.val (fineLast 4 20491744))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band8 := storeFineBlock 4 20491744 edges8 flags8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K8 := storedFineWords 9 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K8 := storedFineWords 15 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges9 := savedNatural (fineEdgePacket micro1048576 4 20495840)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags9 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20495840)) edges9.val (fineLast 4 20495840))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band9 := storeFineBlock 4 20495840 edges9 flags9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K9 := storedFineWords 9 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K9 := storedFineWords 15 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges10 := savedNatural (fineEdgePacket micro1048576 4 20499936)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags10 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20499936)) edges10.val (fineLast 4 20499936))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band10 := storeFineBlock 4 20499936 edges10 flags10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K10 := storedFineWords 9 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K10 := storedFineWords 15 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges11 := savedNatural (fineEdgePacket micro1048576 4 20504032)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags11 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20504032)) edges11.val (fineLast 4 20504032))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band11 := storeFineBlock 4 20504032 edges11 flags11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K11 := storedFineWords 9 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K11 := storedFineWords 15 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges12 := savedNatural (fineEdgePacket micro1048576 4 20508128)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags12 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20508128)) edges12.val (fineLast 4 20508128))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band12 := storeFineBlock 4 20508128 edges12 flags12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K12 := storedFineWords 9 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K12 := storedFineWords 15 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges13 := savedNatural (fineEdgePacket micro1048576 4 20512224)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags13 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20512224)) edges13.val (fineLast 4 20512224))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band13 := storeFineBlock 4 20512224 edges13 flags13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K13 := storedFineWords 9 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K13 := storedFineWords 15 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges14 := savedNatural (fineEdgePacket micro1048576 4 20516320)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags14 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20516320)) edges14.val (fineLast 4 20516320))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band14 := storeFineBlock 4 20516320 edges14 flags14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K14 := storedFineWords 9 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K14 := storedFineWords 15 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.edges15 := savedNatural (fineEdgePacket micro1048576 4 20520416)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.flags15 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20520416)) edges15.val (fineLast 4 20520416))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.band15 := storeFineBlock 4 20520416 edges15 flags15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words9K15 := storedFineWords 9 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages252Details.words15K15 := storedFineWords 15 band15

noncomputable def fineVerified9P252 : AtomPage9 252 := finePage9 252 (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15))))

noncomputable def fineVerified15P252 : GridPage atomGrid15 252 := finePage15 252 (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages254Details
end SourceFineAtomPages254Details
open SourceFineAtomPages254Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges0 := savedNatural (fineEdgePacket micro1048576 4 20590048)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags0 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20590048)) edges0.val (fineLast 4 20590048))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band0 := storeFineBlock 4 20590048 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges1 := savedNatural (fineEdgePacket micro1048576 4 20594144)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags1 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20594144)) edges1.val (fineLast 4 20594144))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band1 := storeFineBlock 4 20594144 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges2 := savedNatural (fineEdgePacket micro1048576 4 20598240)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags2 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20598240)) edges2.val (fineLast 4 20598240))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band2 := storeFineBlock 4 20598240 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges3 := savedNatural (fineEdgePacket micro1048576 4 20602336)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags3 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20602336)) edges3.val (fineLast 4 20602336))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band3 := storeFineBlock 4 20602336 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges4 := savedNatural (fineEdgePacket micro1048576 4 20606432)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags4 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20606432)) edges4.val (fineLast 4 20606432))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band4 := storeFineBlock 4 20606432 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges5 := savedNatural (fineEdgePacket micro1048576 4 20610528)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags5 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20610528)) edges5.val (fineLast 4 20610528))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band5 := storeFineBlock 4 20610528 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges6 := savedNatural (fineEdgePacket micro1048576 4 20614624)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags6 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20614624)) edges6.val (fineLast 4 20614624))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band6 := storeFineBlock 4 20614624 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges7 := savedNatural (fineEdgePacket micro1048576 4 20618720)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags7 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20618720)) edges7.val (fineLast 4 20618720))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band7 := storeFineBlock 4 20618720 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K7 := storedFineWords 15 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges8 := savedNatural (fineEdgePacket micro1048576 4 20622816)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags8 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20622816)) edges8.val (fineLast 4 20622816))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band8 := storeFineBlock 4 20622816 edges8 flags8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K8 := storedFineWords 9 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K8 := storedFineWords 15 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges9 := savedNatural (fineEdgePacket micro1048576 4 20626912)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags9 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20626912)) edges9.val (fineLast 4 20626912))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band9 := storeFineBlock 4 20626912 edges9 flags9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K9 := storedFineWords 9 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K9 := storedFineWords 15 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges10 := savedNatural (fineEdgePacket micro1048576 4 20631008)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags10 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20631008)) edges10.val (fineLast 4 20631008))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band10 := storeFineBlock 4 20631008 edges10 flags10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K10 := storedFineWords 9 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K10 := storedFineWords 15 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges11 := savedNatural (fineEdgePacket micro1048576 4 20635104)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags11 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20635104)) edges11.val (fineLast 4 20635104))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band11 := storeFineBlock 4 20635104 edges11 flags11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K11 := storedFineWords 9 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K11 := storedFineWords 15 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges12 := savedNatural (fineEdgePacket micro1048576 4 20639200)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags12 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20639200)) edges12.val (fineLast 4 20639200))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band12 := storeFineBlock 4 20639200 edges12 flags12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K12 := storedFineWords 9 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K12 := storedFineWords 15 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges13 := savedNatural (fineEdgePacket micro1048576 4 20643296)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags13 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20643296)) edges13.val (fineLast 4 20643296))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band13 := storeFineBlock 4 20643296 edges13 flags13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K13 := storedFineWords 9 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K13 := storedFineWords 15 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges14 := savedNatural (fineEdgePacket micro1048576 4 20647392)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags14 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20647392)) edges14.val (fineLast 4 20647392))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band14 := storeFineBlock 4 20647392 edges14 flags14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K14 := storedFineWords 9 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K14 := storedFineWords 15 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.edges15 := savedNatural (fineEdgePacket micro1048576 4 20651488)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.flags15 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20651488)) edges15.val (fineLast 4 20651488))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.band15 := storeFineBlock 4 20651488 edges15 flags15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words9K15 := storedFineWords 9 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages254Details.words15K15 := storedFineWords 15 band15

noncomputable def fineVerified9P254 : AtomPage9 254 := finePage9 254 (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15))))

noncomputable def fineVerified15P254 : GridPage atomGrid15 254 := finePage15 254 (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages40Details
end SourceFineAtomPages40Details
open SourceFineAtomPages40Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 6565344)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6565344)) edges0.val (fineLast 6 6565344))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.band0 := storeFineBlock 6 6565344 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 6581728)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6581728)) edges1.val (fineLast 6 6581728))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.band1 := storeFineBlock 6 6581728 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 6598112)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6598112)) edges2.val (fineLast 6 6598112))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.band2 := storeFineBlock 6 6598112 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 6614496)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6614496)) edges3.val (fineLast 6 6614496))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.band3 := storeFineBlock 6 6614496 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages40Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P40 : AtomPage9 40 := finePage9 40 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P40 : GridPage atomGrid15 40 := finePage15 40 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages55Details
end SourceFineAtomPages55Details
open SourceFineAtomPages55Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 7548384)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7548384)) edges0.val (fineLast 6 7548384))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.band0 := storeFineBlock 6 7548384 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 7564768)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7564768)) edges1.val (fineLast 6 7564768))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.band1 := storeFineBlock 6 7564768 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 7581152)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7581152)) edges2.val (fineLast 6 7581152))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.band2 := storeFineBlock 6 7581152 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 7597536)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7597536)) edges3.val (fineLast 6 7597536))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.band3 := storeFineBlock 6 7597536 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages55Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P55 : AtomPage9 55 := finePage9 55 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P55 : GridPage atomGrid15 55 := finePage15 55 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages59Details
end SourceFineAtomPages59Details
open SourceFineAtomPages59Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 7810528)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7810528)) edges0.val (fineLast 6 7810528))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.band0 := storeFineBlock 6 7810528 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 7826912)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7826912)) edges1.val (fineLast 6 7826912))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.band1 := storeFineBlock 6 7826912 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 7843296)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7843296)) edges2.val (fineLast 6 7843296))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.band2 := storeFineBlock 6 7843296 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 7859680)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7859680)) edges3.val (fineLast 6 7859680))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.band3 := storeFineBlock 6 7859680 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages59Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P59 : AtomPage9 59 := finePage9 59 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P59 : GridPage atomGrid15 59 := finePage15 59 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages63Details
end SourceFineAtomPages63Details
open SourceFineAtomPages63Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 8072672)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8072672)) edges0.val (fineLast 6 8072672))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.band0 := storeFineBlock 6 8072672 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 8089056)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8089056)) edges1.val (fineLast 6 8089056))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.band1 := storeFineBlock 6 8089056 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 8105440)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8105440)) edges2.val (fineLast 6 8105440))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.band2 := storeFineBlock 6 8105440 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 8121824)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8121824)) edges3.val (fineLast 6 8121824))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.band3 := storeFineBlock 6 8121824 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages63Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P63 : AtomPage9 63 := finePage9 63 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P63 : GridPage atomGrid15 63 := finePage15 63 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages88Details
end SourceFineAtomPages88Details
open SourceFineAtomPages88Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 9711072)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9711072)) edges0.val (fineLast 6 9711072))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.band0 := storeFineBlock 6 9711072 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 9727456)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9727456)) edges1.val (fineLast 6 9727456))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.band1 := storeFineBlock 6 9727456 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 9743840)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9743840)) edges2.val (fineLast 6 9743840))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.band2 := storeFineBlock 6 9743840 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 9760224)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9760224)) edges3.val (fineLast 6 9760224))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.band3 := storeFineBlock 6 9760224 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages88Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P88 : AtomPage9 88 := finePage9 88 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P88 : GridPage atomGrid15 88 := finePage15 88 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages96Details
end SourceFineAtomPages96Details
open SourceFineAtomPages96Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 10235360)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10235360)) edges0.val (fineLast 6 10235360))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.band0 := storeFineBlock 6 10235360 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 10251744)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10251744)) edges1.val (fineLast 6 10251744))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.band1 := storeFineBlock 6 10251744 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 10268128)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10268128)) edges2.val (fineLast 6 10268128))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.band2 := storeFineBlock 6 10268128 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 10284512)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10284512)) edges3.val (fineLast 6 10284512))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.band3 := storeFineBlock 6 10284512 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages96Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P96 : AtomPage9 96 := finePage9 96 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P96 : GridPage atomGrid15 96 := finePage15 96 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def residueMap39 : ResidueTable 39 :=
  ⟨24,0x26252322201f1d1c191716141311100e0b0a080705040201,0x1716ff1514ff1312ff1110ffff0fff0e0dff0c0bff0a09ff08ffff0706ff0504ff0302ff0100ff,0xc060510030213080d0e1601090a0f0415140712110b1701000c090a06050f10030415021314070812110d0e0b171602010013140c09070a060812050f110d100e0b0304171615030d07000e0f0c021213161106010405150b080917100a14040e120a001510110c16030f0814010b060702170d0509130502010f1100130d140c100e09070b030a0417060816151206030d01040700050e0f150b0c02080912171013160a1411070f13061509030016050b0a0d0c120117140e021104081008040e1401120a0b00150607101102170c0d05160309130f090502070b010f0311000a04130d17061408160c1015120e0a10080b05041116020e000314170915010613120c0f070d0b1114150f0a160e131005001712070409010d080203060c0c060302080d010904071217000510130e160a0f1514110b0d070f0c121306011509171403000e02161104050b08100a0e1215100c16081406170d13040a0011030f010b070205090f13090316050d0c17021110070615000b0a1201140e040810080411020e141701120c0d0a0b05160003091506130f0711140a16131017120908020c0b150f0e05000704010d0306121516080617040a030b07090e100c140d1300110f0102051309050d170207060b0114080f03160c111015000a120e04140a101709080b150504010611161312020c0f0e00070d0315161704030b0e100d110f051208060a07090c141300010216170b0e0d11120807141302150403100f05060a090c0001170b1112071415040f0a0901160e0d081302031005060c00,by decide,by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def residueMap39_validCertificate : PLift (residueMap39.Valid) :=
  ⟨by
  apply residueMap39.valid_of_checked
  unfold ResidueTable.Checked
  decide +kernel⟩

theorem residueMap39_valid : residueMap39.Valid := residueMap39_validCertificate.down

end Goldbach.SmallCompositeAP
end

import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources122
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P1S2G3 : TargetPiece 96 (edgeSequence bandLayout1048576 1 2) 49152 16384 :=
  (compactConsecutiveSlice bandLayout1048576 1 2 49152 16384 12 3 (by decide) (by decide) (fun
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

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages116Details
end SourceFineAtomPages116Details
open SourceFineAtomPages116Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 11546080)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11546080)) edges0.val (fineLast 6 11546080))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.band0 := storeFineBlock 6 11546080 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 11562464)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11562464)) edges1.val (fineLast 6 11562464))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.band1 := storeFineBlock 6 11562464 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 11578848)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11578848)) edges2.val (fineLast 6 11578848))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.band2 := storeFineBlock 6 11578848 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 11595232)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11595232)) edges3.val (fineLast 6 11595232))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.band3 := storeFineBlock 6 11595232 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages116Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P116 : AtomPage9 116 := finePage9 116 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P116 : GridPage atomGrid15 116 := finePage15 116 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages12Details
end SourceFineAtomPages12Details
open SourceFineAtomPages12Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 4730336)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4730336)) edges0.val (fineLast 6 4730336))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.band0 := storeFineBlock 6 4730336 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 4746720)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4746720)) edges1.val (fineLast 6 4746720))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.band1 := storeFineBlock 6 4746720 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 4763104)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4763104)) edges2.val (fineLast 6 4763104))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.band2 := storeFineBlock 6 4763104 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 4779488)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4779488)) edges3.val (fineLast 6 4779488))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.band3 := storeFineBlock 6 4779488 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages12Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P12 : AtomPage9 12 := finePage9 12 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P12 : GridPage atomGrid15 12 := finePage15 12 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages132Details
end SourceFineAtomPages132Details
open SourceFineAtomPages132Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 12594656)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12594656)) edges0.val (fineLast 6 12594656))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.band0 := storeFineBlock 6 12594656 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 12611040)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12611040)) edges1.val (fineLast 6 12611040))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.band1 := storeFineBlock 6 12611040 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 12627424)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12627424)) edges2.val (fineLast 6 12627424))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.band2 := storeFineBlock 6 12627424 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 12643808)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12643808)) edges3.val (fineLast 6 12643808))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.band3 := storeFineBlock 6 12643808 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages132Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P132 : AtomPage9 132 := finePage9 132 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P132 : GridPage atomGrid15 132 := finePage15 132 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages141Details
end SourceFineAtomPages141Details
open SourceFineAtomPages141Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 13184480)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13184480)) edges0.val (fineLast 6 13184480))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.band0 := storeFineBlock 6 13184480 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 13200864)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13200864)) edges1.val (fineLast 6 13200864))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.band1 := storeFineBlock 6 13200864 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 13217248)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13217248)) edges2.val (fineLast 6 13217248))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.band2 := storeFineBlock 6 13217248 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 13233632)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13233632)) edges3.val (fineLast 6 13233632))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.band3 := storeFineBlock 6 13233632 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages141Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P141 : AtomPage9 141 := finePage9 141 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P141 : GridPage atomGrid15 141 := finePage15 141 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages151Details
end SourceFineAtomPages151Details
open SourceFineAtomPages151Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 13839840)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13839840)) edges0.val (fineLast 6 13839840))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.band0 := storeFineBlock 6 13839840 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 13856224)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13856224)) edges1.val (fineLast 6 13856224))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.band1 := storeFineBlock 6 13856224 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 13872608)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13872608)) edges2.val (fineLast 6 13872608))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.band2 := storeFineBlock 6 13872608 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 13888992)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13888992)) edges3.val (fineLast 6 13888992))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.band3 := storeFineBlock 6 13888992 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages151Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P151 : AtomPage9 151 := finePage9 151 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P151 : GridPage atomGrid15 151 := finePage15 151 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages153Details
end SourceFineAtomPages153Details
open SourceFineAtomPages153Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 13970912)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13970912)) edges0.val (fineLast 6 13970912))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.band0 := storeFineBlock 6 13970912 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 13987296)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13987296)) edges1.val (fineLast 6 13987296))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.band1 := storeFineBlock 6 13987296 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 14003680)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14003680)) edges2.val (fineLast 6 14003680))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.band2 := storeFineBlock 6 14003680 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 14020064)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14020064)) edges3.val (fineLast 6 14020064))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.band3 := storeFineBlock 6 14020064 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages153Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P153 : AtomPage9 153 := finePage9 153 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P153 : GridPage atomGrid15 153 := finePage15 153 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages180Details
end SourceFineAtomPages180Details
open SourceFineAtomPages180Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 15740384)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15740384)) edges0.val (fineLast 6 15740384))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.band0 := storeFineBlock 6 15740384 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 15756768)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15756768)) edges1.val (fineLast 6 15756768))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.band1 := storeFineBlock 6 15756768 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 15773152)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15773152)) edges2.val (fineLast 6 15773152))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.band2 := storeFineBlock 6 15773152 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 15789536)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15789536)) edges3.val (fineLast 6 15789536))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.band3 := storeFineBlock 6 15789536 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages180Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P180 : AtomPage9 180 := finePage9 180 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P180 : GridPage atomGrid15 180 := finePage15 180 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages208Details
end SourceFineAtomPages208Details
open SourceFineAtomPages208Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 17575392)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17575392)) edges0.val (fineLast 6 17575392))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.band0 := storeFineBlock 6 17575392 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 17591776)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17591776)) edges1.val (fineLast 6 17591776))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.band1 := storeFineBlock 6 17591776 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 17608160)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17608160)) edges2.val (fineLast 6 17608160))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.band2 := storeFineBlock 6 17608160 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 17624544)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17624544)) edges3.val (fineLast 6 17624544))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.band3 := storeFineBlock 6 17624544 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages208Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P208 : AtomPage9 208 := finePage9 208 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P208 : GridPage atomGrid15 208 := finePage15 208 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages260Details
end SourceFineAtomPages260Details
open SourceFineAtomPages260Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges0 := savedNatural (fineEdgePacket micro1048576 4 20983264)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags0 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20983264)) edges0.val (fineLast 4 20983264))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band0 := storeFineBlock 4 20983264 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges1 := savedNatural (fineEdgePacket micro1048576 4 20987360)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags1 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20987360)) edges1.val (fineLast 4 20987360))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band1 := storeFineBlock 4 20987360 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges2 := savedNatural (fineEdgePacket micro1048576 4 20991456)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags2 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20991456)) edges2.val (fineLast 4 20991456))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band2 := storeFineBlock 4 20991456 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges3 := savedNatural (fineEdgePacket micro1048576 4 20995552)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags3 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20995552)) edges3.val (fineLast 4 20995552))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band3 := storeFineBlock 4 20995552 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges4 := savedNatural (fineEdgePacket micro1048576 4 20999648)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags4 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20999648)) edges4.val (fineLast 4 20999648))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band4 := storeFineBlock 4 20999648 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges5 := savedNatural (fineEdgePacket micro1048576 4 21003744)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags5 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21003744)) edges5.val (fineLast 4 21003744))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band5 := storeFineBlock 4 21003744 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges6 := savedNatural (fineEdgePacket micro1048576 4 21007840)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags6 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21007840)) edges6.val (fineLast 4 21007840))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band6 := storeFineBlock 4 21007840 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges7 := savedNatural (fineEdgePacket micro1048576 4 21011936)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags7 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21011936)) edges7.val (fineLast 4 21011936))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band7 := storeFineBlock 4 21011936 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K7 := storedFineWords 15 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges8 := savedNatural (fineEdgePacket micro1048576 4 21016032)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags8 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21016032)) edges8.val (fineLast 4 21016032))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band8 := storeFineBlock 4 21016032 edges8 flags8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K8 := storedFineWords 9 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K8 := storedFineWords 15 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges9 := savedNatural (fineEdgePacket micro1048576 4 21020128)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags9 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21020128)) edges9.val (fineLast 4 21020128))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band9 := storeFineBlock 4 21020128 edges9 flags9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K9 := storedFineWords 9 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K9 := storedFineWords 15 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges10 := savedNatural (fineEdgePacket micro1048576 4 21024224)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags10 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21024224)) edges10.val (fineLast 4 21024224))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band10 := storeFineBlock 4 21024224 edges10 flags10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K10 := storedFineWords 9 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K10 := storedFineWords 15 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges11 := savedNatural (fineEdgePacket micro1048576 4 21028320)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags11 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21028320)) edges11.val (fineLast 4 21028320))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band11 := storeFineBlock 4 21028320 edges11 flags11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K11 := storedFineWords 9 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K11 := storedFineWords 15 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges12 := savedNatural (fineEdgePacket micro1048576 4 21032416)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags12 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21032416)) edges12.val (fineLast 4 21032416))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band12 := storeFineBlock 4 21032416 edges12 flags12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K12 := storedFineWords 9 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K12 := storedFineWords 15 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges13 := savedNatural (fineEdgePacket micro1048576 4 21036512)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags13 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21036512)) edges13.val (fineLast 4 21036512))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band13 := storeFineBlock 4 21036512 edges13 flags13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K13 := storedFineWords 9 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K13 := storedFineWords 15 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges14 := savedNatural (fineEdgePacket micro1048576 4 21040608)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags14 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21040608)) edges14.val (fineLast 4 21040608))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band14 := storeFineBlock 4 21040608 edges14 flags14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K14 := storedFineWords 9 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K14 := storedFineWords 15 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.edges15 := savedNatural (fineEdgePacket micro1048576 4 21044704)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.flags15 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 21044704)) edges15.val (fineLast 4 21044704))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.band15 := storeFineBlock 4 21044704 edges15 flags15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words9K15 := storedFineWords 9 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages260Details.words15K15 := storedFineWords 15 band15

noncomputable def fineVerified9P260 : AtomPage9 260 := finePage9 260 (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15))))

noncomputable def fineVerified15P260 : GridPage atomGrid15 260 := finePage15 260 (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages35Details
end SourceFineAtomPages35Details
open SourceFineAtomPages35Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 6237664)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6237664)) edges0.val (fineLast 6 6237664))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.band0 := storeFineBlock 6 6237664 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 6254048)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6254048)) edges1.val (fineLast 6 6254048))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.band1 := storeFineBlock 6 6254048 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 6270432)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6270432)) edges2.val (fineLast 6 6270432))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.band2 := storeFineBlock 6 6270432 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 6286816)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6286816)) edges3.val (fineLast 6 6286816))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.band3 := storeFineBlock 6 6286816 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages35Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P35 : AtomPage9 35 := finePage9 35 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P35 : GridPage atomGrid15 35 := finePage15 35 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages5Details
end SourceFineAtomPages5Details
open SourceFineAtomPages5Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 4271584)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4271584)) edges0.val (fineLast 6 4271584))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.band0 := storeFineBlock 6 4271584 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 4287968)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4287968)) edges1.val (fineLast 6 4287968))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.band1 := storeFineBlock 6 4287968 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 4304352)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4304352)) edges2.val (fineLast 6 4304352))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.band2 := storeFineBlock 6 4304352 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 4320736)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4320736)) edges3.val (fineLast 6 4320736))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.band3 := storeFineBlock 6 4320736 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages5Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P5 : AtomPage9 5 := finePage9 5 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P5 : GridPage atomGrid15 5 := finePage15 5 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages76Details
end SourceFineAtomPages76Details
open SourceFineAtomPages76Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 8924640)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8924640)) edges0.val (fineLast 6 8924640))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.band0 := storeFineBlock 6 8924640 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 8941024)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8941024)) edges1.val (fineLast 6 8941024))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.band1 := storeFineBlock 6 8941024 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 8957408)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8957408)) edges2.val (fineLast 6 8957408))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.band2 := storeFineBlock 6 8957408 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 8973792)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8973792)) edges3.val (fineLast 6 8973792))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.band3 := storeFineBlock 6 8973792 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages76Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P76 : AtomPage9 76 := finePage9 76 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P76 : GridPage atomGrid15 76 := finePage15 76 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages89Details
end SourceFineAtomPages89Details
open SourceFineAtomPages89Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 9776608)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9776608)) edges0.val (fineLast 6 9776608))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.band0 := storeFineBlock 6 9776608 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 9792992)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9792992)) edges1.val (fineLast 6 9792992))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.band1 := storeFineBlock 6 9792992 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 9809376)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9809376)) edges2.val (fineLast 6 9809376))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.band2 := storeFineBlock 6 9809376 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 9825760)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9825760)) edges3.val (fineLast 6 9825760))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.band3 := storeFineBlock 6 9825760 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages89Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P89 : AtomPage9 89 := finePage9 89 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P89 : GridPage atomGrid15 89 := finePage15 89 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages95Details
end SourceFineAtomPages95Details
open SourceFineAtomPages95Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 10169824)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10169824)) edges0.val (fineLast 6 10169824))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.band0 := storeFineBlock 6 10169824 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 10186208)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10186208)) edges1.val (fineLast 6 10186208))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.band1 := storeFineBlock 6 10186208 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 10202592)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10202592)) edges2.val (fineLast 6 10202592))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.band2 := storeFineBlock 6 10202592 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 10218976)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10218976)) edges3.val (fineLast 6 10218976))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.band3 := storeFineBlock 6 10218976 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages95Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P95 : AtomPage9 95 := finePage9 95 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P95 : GridPage atomGrid15 95 := finePage15 95 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At416Certificate : PLift (DiscrepancyRange33 416 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At416 : DiscrepancyRange33 416 32 := rankRun33At416Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def residueMap49 : ResidueTable 49 :=
  ⟨42,0x302f2e2d2c2b2928272625242221201f1e1d1b1a1918171614131211100f0d0c0b0a0908060504030201,0x292827262524ff232221201f1eff1d1c1b1a1918ff171615141312ff11100f0e0d0cff0b0a09080706ff050403020100ff,0x151c1f082324090407261d1e2716191a17181b28010e11120f1013020b0c032225200506210a0d142901000e15111c1f12080f2310132402090b04070c26031d22251e2027051619061a21170a0d18141b29280216000b19151a1c0c171f0308221823251b2028240501090e0406110721260a121d0d0f14101e29132703011d00220e1525111e1c20271f051216080f192306101a211317240a02090d0b1804141b07290c282604170f2000071005152618131c1d1b02061f280b21081e010a23270e0c0d1611031424192229091a12250502011609000b0e19041506111a071c210c17261f0a03121d080d220f18231425101b1e292013282724060310011a1d002122130e1724150a2502111e091c0d200b1827041f1405121b160708290c0f281926230718022123162500261b0b0a191220151d280d241a0f051c010c140917101f1e0e03290413060827112208041e17010f200a002307270e100c050d15261618111303141c241d191b022206291f091a28120b25210919110c0a081b130500041a030d231e280215071712221427010b061c260f252924160e211f1d1810200a0503021201161d0908000d220b0f0e181904231514062510111b1a1e071c2921200c1328172726241f0b1a1f221b2411260d1027001708252809061d141316150c2320010421122902191c0318050e070a0f1e0c1b040d0217060f161f201100032807140b2421101908051e152201262918090a131a2312271c250e1d0d0620030b1001181a271d041f001421052213120e1b171607240815290a250c020f1128191e2609231c0e1c1223130926221e051921142800111f0f02040c1d25271a0a182901150810240b0703201606170d1b0f0705181c022101230c16140925170010261b1f0b1e0a0e03192912042015131d062808270d1124221a101d210e24251c0b271412072823031a00130a110920181f16290f260601221715021e0d04051b080c1911081304031e1714011c0f241d20190a1b00230207222706290e1f10090c051a0d2815120b26251621181209221914110c270a01080b061b1c132605000f04251a292403160d0e231e21281f021d181510072017131e140f1d0a07060e09052825180803171c1900022729100d12262111040124201b23221f0c1a150b16140a0605250302101211011b1a161e1d0709081c00290d2120220c0b130f0e2818171927260424231f15151f2324042627191718280e0f130b0c2220210d29001c0809071d1e161a1b0111121002032505060a14160b151a0c1f22231b20240104112126120d1029270200191c17030818252805090e06070a1d0f141e131720071015181d021f28211e230e0d160324291a25040f000526131c1b060b08010a270c11141922091218211625260b1215280d1a050c09101f0e29062722070223001b0a19201d240f1c0114171e0304130811190c081b05040d1e021517220106260f29161f182009110a13001a032328071214270b1c25240e211d101a2224110d270828061d13152004122919030e0a1e0b1f1b26100017250914160c230121021c1805070f1b0d1706162003070b241008150129180a1a27251d0c04020f1f110028142119051e2226091323121c0e1c2309261e1928110f020c250a291508240716171b0e121322052114001f041d271a1801100b0320060d1d0e251c2712231a130a091829260122151e0508191021240b140728030011201f160f0617020d041b0c1e0f0a070e0518031c1902291221040120230c151613141d0609282508170027100d2611241b221f1a0b1f2426271728130c2021291c071e1a1b111025061415230419180e0f0b220d0008091d1601120203050a2010181d1f210e162429250f261c060b012714221217071502281e230d031a040005131b080a0c11190921250b12281a091f290622021b191d241c14031311181626150d050c100e270723000a200f01171e04082211270806130429030e1e1f101709140c011c050f1a240d281d152012190a0b1b260025162321021807232619280f0c290807161b1205141f0427180b200d1c091e1102250a1524170e132221001d1a011003062427281320291e1b10251423180f220d081d12030a1f26170c211c071a11061504190e0b00091601020525121a0929221924140311160d0c0e27230a011e08210b281f06021b1d1c1318261505100700200f170426280c29071b1404180b0d09020a241713211a100623190f081612051f27201c1e1125150e22001d01032713291e10140f0d1d120a2621071106040e0901052428201b2523182208031f170c1c1a15190b00160228291b14180d0a17211a0619160527201e25221d03260c07040b0902241310230f08121f1c11150e000129140d0a210605202522030c0b0213100f12110e01281b18171a1916271e1d260704092423081f1c1500,by decide,by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def residueMap49_validCertificate : PLift (residueMap49.Valid) :=
  ⟨by
  apply residueMap49.valid_of_checked
  unfold ResidueTable.Checked
  decide +kernel⟩

theorem residueMap49_valid : residueMap49.Valid := residueMap49_validCertificate.down

end Goldbach.SmallCompositeAP
end

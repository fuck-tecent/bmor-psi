import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources122
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources15
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P2S0G4 : TargetPiece 96 (edgeSequence bandLayout1048576 2 0) 65536 16384 :=
  (compactConsecutiveSlice bandLayout1048576 2 0 65536 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1637
    | 1 => savedPage _ _ _ fourValue1048576D12J1638
    | 2 => savedPage _ _ _ fourValue1048576D12J1639
    | 3 => savedPage _ _ _ fourValue1048576D12J1640
    | 4 => savedPage _ _ _ fourValue1048576D12J1641
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P3S2G4 : TargetPiece 96 (edgeSequence bandLayout1048576 3 2) 65536 16384 :=
  (compactConsecutiveSlice bandLayout1048576 3 2 65536 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1701
    | 1 => savedPage _ _ _ fourValue1048576D12J1702
    | 2 => savedPage _ _ _ fourValue1048576D12J1703
    | 3 => savedPage _ _ _ fourValue1048576D12J1704
    | 4 => savedPage _ _ _ fourValue1048576D12J1705
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fastEdges1048576_1_1 : {v : ℕ // v=phaseEdges bandLayout1048576 1 1} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (fastPhaseEdges_eq _ phaseRoom1048576 1 1)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fastEdges1048576_2_1 : {v : ℕ // v=phaseEdges bandLayout1048576 2 1} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (fastPhaseEdges_eq _ phaseRoom1048576 2 1)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages126Details
end SourceFineAtomPages126Details
open SourceFineAtomPages126Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 12201440)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12201440)) edges0.val (fineLast 6 12201440))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.band0 := storeFineBlock 6 12201440 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 12217824)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12217824)) edges1.val (fineLast 6 12217824))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.band1 := storeFineBlock 6 12217824 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 12234208)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12234208)) edges2.val (fineLast 6 12234208))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.band2 := storeFineBlock 6 12234208 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 12250592)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12250592)) edges3.val (fineLast 6 12250592))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.band3 := storeFineBlock 6 12250592 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages126Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P126 : AtomPage9 126 := finePage9 126 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P126 : GridPage atomGrid15 126 := finePage15 126 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages130Details
end SourceFineAtomPages130Details
open SourceFineAtomPages130Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 12463584)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12463584)) edges0.val (fineLast 6 12463584))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.band0 := storeFineBlock 6 12463584 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 12479968)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12479968)) edges1.val (fineLast 6 12479968))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.band1 := storeFineBlock 6 12479968 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 12496352)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12496352)) edges2.val (fineLast 6 12496352))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.band2 := storeFineBlock 6 12496352 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 12512736)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12512736)) edges3.val (fineLast 6 12512736))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.band3 := storeFineBlock 6 12512736 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages130Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P130 : AtomPage9 130 := finePage9 130 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P130 : GridPage atomGrid15 130 := finePage15 130 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages134Details
end SourceFineAtomPages134Details
open SourceFineAtomPages134Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 12725728)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12725728)) edges0.val (fineLast 6 12725728))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.band0 := storeFineBlock 6 12725728 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 12742112)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12742112)) edges1.val (fineLast 6 12742112))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.band1 := storeFineBlock 6 12742112 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 12758496)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12758496)) edges2.val (fineLast 6 12758496))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.band2 := storeFineBlock 6 12758496 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 12774880)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12774880)) edges3.val (fineLast 6 12774880))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.band3 := storeFineBlock 6 12774880 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages134Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P134 : AtomPage9 134 := finePage9 134 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P134 : GridPage atomGrid15 134 := finePage15 134 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages142Details
end SourceFineAtomPages142Details
open SourceFineAtomPages142Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 13250016)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13250016)) edges0.val (fineLast 6 13250016))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.band0 := storeFineBlock 6 13250016 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 13266400)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13266400)) edges1.val (fineLast 6 13266400))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.band1 := storeFineBlock 6 13266400 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 13282784)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13282784)) edges2.val (fineLast 6 13282784))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.band2 := storeFineBlock 6 13282784 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 13299168)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13299168)) edges3.val (fineLast 6 13299168))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.band3 := storeFineBlock 6 13299168 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages142Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P142 : AtomPage9 142 := finePage9 142 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P142 : GridPage atomGrid15 142 := finePage15 142 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages147Details
end SourceFineAtomPages147Details
open SourceFineAtomPages147Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 13577696)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13577696)) edges0.val (fineLast 6 13577696))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.band0 := storeFineBlock 6 13577696 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 13594080)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13594080)) edges1.val (fineLast 6 13594080))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.band1 := storeFineBlock 6 13594080 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 13610464)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13610464)) edges2.val (fineLast 6 13610464))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.band2 := storeFineBlock 6 13610464 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 13626848)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13626848)) edges3.val (fineLast 6 13626848))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.band3 := storeFineBlock 6 13626848 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages147Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P147 : AtomPage9 147 := finePage9 147 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P147 : GridPage atomGrid15 147 := finePage15 147 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages148Details
end SourceFineAtomPages148Details
open SourceFineAtomPages148Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 13643232)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13643232)) edges0.val (fineLast 6 13643232))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.band0 := storeFineBlock 6 13643232 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 13659616)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13659616)) edges1.val (fineLast 6 13659616))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.band1 := storeFineBlock 6 13659616 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 13676000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13676000)) edges2.val (fineLast 6 13676000))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.band2 := storeFineBlock 6 13676000 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 13692384)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13692384)) edges3.val (fineLast 6 13692384))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.band3 := storeFineBlock 6 13692384 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages148Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P148 : AtomPage9 148 := finePage9 148 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P148 : GridPage atomGrid15 148 := finePage15 148 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages156Details
end SourceFineAtomPages156Details
open SourceFineAtomPages156Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 14167520)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14167520)) edges0.val (fineLast 6 14167520))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.band0 := storeFineBlock 6 14167520 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 14183904)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14183904)) edges1.val (fineLast 6 14183904))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.band1 := storeFineBlock 6 14183904 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 14200288)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14200288)) edges2.val (fineLast 6 14200288))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.band2 := storeFineBlock 6 14200288 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 14216672)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14216672)) edges3.val (fineLast 6 14216672))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.band3 := storeFineBlock 6 14216672 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages156Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P156 : AtomPage9 156 := finePage9 156 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P156 : GridPage atomGrid15 156 := finePage15 156 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages166Details
end SourceFineAtomPages166Details
open SourceFineAtomPages166Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 14822880)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14822880)) edges0.val (fineLast 6 14822880))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.band0 := storeFineBlock 6 14822880 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 14839264)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14839264)) edges1.val (fineLast 6 14839264))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.band1 := storeFineBlock 6 14839264 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 14855648)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14855648)) edges2.val (fineLast 6 14855648))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.band2 := storeFineBlock 6 14855648 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 14872032)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14872032)) edges3.val (fineLast 6 14872032))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.band3 := storeFineBlock 6 14872032 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages166Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P166 : AtomPage9 166 := finePage9 166 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P166 : GridPage atomGrid15 166 := finePage15 166 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages233Details
end SourceFineAtomPages233Details
open SourceFineAtomPages233Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.edges0 := savedNatural (fineEdgePacket micro1048576 5 19213792)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.flags0 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19213792)) edges0.val (fineLast 5 19213792))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.band0 := storeFineBlock 5 19213792 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.edges1 := savedNatural (fineEdgePacket micro1048576 5 19221984)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.flags1 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19221984)) edges1.val (fineLast 5 19221984))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.band1 := storeFineBlock 5 19221984 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.edges2 := savedNatural (fineEdgePacket micro1048576 5 19230176)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.flags2 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19230176)) edges2.val (fineLast 5 19230176))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.band2 := storeFineBlock 5 19230176 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.edges3 := savedNatural (fineEdgePacket micro1048576 5 19238368)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.flags3 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19238368)) edges3.val (fineLast 5 19238368))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.band3 := storeFineBlock 5 19238368 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.edges4 := savedNatural (fineEdgePacket micro1048576 5 19246560)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.flags4 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19246560)) edges4.val (fineLast 5 19246560))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.band4 := storeFineBlock 5 19246560 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.edges5 := savedNatural (fineEdgePacket micro1048576 5 19254752)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.flags5 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19254752)) edges5.val (fineLast 5 19254752))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.band5 := storeFineBlock 5 19254752 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.edges6 := savedNatural (fineEdgePacket micro1048576 5 19262944)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.flags6 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19262944)) edges6.val (fineLast 5 19262944))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.band6 := storeFineBlock 5 19262944 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.edges7 := savedNatural (fineEdgePacket micro1048576 5 19271136)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.flags7 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19271136)) edges7.val (fineLast 5 19271136))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.band7 := storeFineBlock 5 19271136 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages233Details.words15K7 := storedFineWords 15 band7

noncomputable def fineVerified9P233 : AtomPage9 233 := finePage9 233 (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7)))

noncomputable def fineVerified15P233 : GridPage atomGrid15 233 := finePage15 233 (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7)))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages239Details
end SourceFineAtomPages239Details
open SourceFineAtomPages239Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.edges0 := savedNatural (fineEdgePacket micro1048576 5 19607008)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.flags0 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19607008)) edges0.val (fineLast 5 19607008))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.band0 := storeFineBlock 5 19607008 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.edges1 := savedNatural (fineEdgePacket micro1048576 5 19615200)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.flags1 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19615200)) edges1.val (fineLast 5 19615200))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.band1 := storeFineBlock 5 19615200 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.edges2 := savedNatural (fineEdgePacket micro1048576 5 19623392)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.flags2 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19623392)) edges2.val (fineLast 5 19623392))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.band2 := storeFineBlock 5 19623392 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.edges3 := savedNatural (fineEdgePacket micro1048576 5 19631584)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.flags3 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19631584)) edges3.val (fineLast 5 19631584))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.band3 := storeFineBlock 5 19631584 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.edges4 := savedNatural (fineEdgePacket micro1048576 5 19639776)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.flags4 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19639776)) edges4.val (fineLast 5 19639776))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.band4 := storeFineBlock 5 19639776 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.edges5 := savedNatural (fineEdgePacket micro1048576 5 19647968)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.flags5 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19647968)) edges5.val (fineLast 5 19647968))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.band5 := storeFineBlock 5 19647968 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.edges6 := savedNatural (fineEdgePacket micro1048576 5 19656160)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.flags6 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19656160)) edges6.val (fineLast 5 19656160))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.band6 := storeFineBlock 5 19656160 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.edges7 := savedNatural (fineEdgePacket micro1048576 5 19664352)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.flags7 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19664352)) edges7.val (fineLast 5 19664352))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.band7 := storeFineBlock 5 19664352 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages239Details.words15K7 := storedFineWords 15 band7

noncomputable def fineVerified9P239 : AtomPage9 239 := finePage9 239 (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7)))

noncomputable def fineVerified15P239 : GridPage atomGrid15 239 := finePage15 239 (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7)))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages31Details
end SourceFineAtomPages31Details
open SourceFineAtomPages31Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 5975520)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5975520)) edges0.val (fineLast 6 5975520))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.band0 := storeFineBlock 6 5975520 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 5991904)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5991904)) edges1.val (fineLast 6 5991904))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.band1 := storeFineBlock 6 5991904 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 6008288)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6008288)) edges2.val (fineLast 6 6008288))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.band2 := storeFineBlock 6 6008288 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 6024672)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 6024672)) edges3.val (fineLast 6 6024672))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.band3 := storeFineBlock 6 6024672 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages31Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P31 : AtomPage9 31 := finePage9 31 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P31 : GridPage atomGrid15 31 := finePage15 31 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages66Details
end SourceFineAtomPages66Details
open SourceFineAtomPages66Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 8269280)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8269280)) edges0.val (fineLast 6 8269280))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.band0 := storeFineBlock 6 8269280 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 8285664)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8285664)) edges1.val (fineLast 6 8285664))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.band1 := storeFineBlock 6 8285664 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 8302048)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8302048)) edges2.val (fineLast 6 8302048))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.band2 := storeFineBlock 6 8302048 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 8318432)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8318432)) edges3.val (fineLast 6 8318432))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.band3 := storeFineBlock 6 8318432 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages66Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P66 : AtomPage9 66 := finePage9 66 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P66 : GridPage atomGrid15 66 := finePage15 66 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages97Details
end SourceFineAtomPages97Details
open SourceFineAtomPages97Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 10300896)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10300896)) edges0.val (fineLast 6 10300896))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.band0 := storeFineBlock 6 10300896 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 10317280)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10317280)) edges1.val (fineLast 6 10317280))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.band1 := storeFineBlock 6 10317280 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 10333664)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10333664)) edges2.val (fineLast 6 10333664))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.band2 := storeFineBlock 6 10333664 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 10350048)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10350048)) edges3.val (fineLast 6 10350048))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.band3 := storeFineBlock 6 10350048 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages97Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P97 : AtomPage9 97 := finePage9 97 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P97 : GridPage atomGrid15 97 := finePage15 97 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages98Details
end SourceFineAtomPages98Details
open SourceFineAtomPages98Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 10366432)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10366432)) edges0.val (fineLast 6 10366432))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.band0 := storeFineBlock 6 10366432 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 10382816)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10382816)) edges1.val (fineLast 6 10382816))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.band1 := storeFineBlock 6 10382816 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 10399200)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10399200)) edges2.val (fineLast 6 10399200))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.band2 := storeFineBlock 6 10399200 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 10415584)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10415584)) edges3.val (fineLast 6 10415584))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.band3 := storeFineBlock 6 10415584 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages98Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P98 : AtomPage9 98 := finePage9 98 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P98 : GridPage atomGrid15 98 := finePage15 98 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def residueMap27 : ResidueTable 27 :=
  ⟨18,0x1a191716141311100e0d0b0a080705040201,0x1110ff0f0eff0d0cff0b0aff0908ff0706ff0504ff0302ff0100ff,0x90407020b0c0310010e05060f0a0d08110100090e050407060f020b0a0d0c030811100201000b0a090e0d0c05040308070611100f030a05000d0209100b0601080f04110c070e040b0e0f0007100508090c010a110203060d0502010403000b08070a0906110e0d100f0c06030a010805000f040d02110c0910070e0b070c0f080b100d00030e110401060902050a080d06051003020700110a0f0e010c0b040909040b0c010e0f0a11000702031005060d080a050209060104110e03000d100b080f0c070b0e0710090c11020d040f000508010a03060c0f100d0e1106090a07080b0003040102050d060302110a010c0908051007000f0e0b040e070c11040f0801060b1009020d00050a030f10110607080304050c0d0e090a0b000102101108030c0d0a0b020f060704050e09000111080d0a0f06050e0110030c0b0207040900,by decide,by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def residueMap27_validCertificate : PLift (residueMap27.Valid) :=
  ⟨by
  apply residueMap27.valid_of_checked
  unfold ResidueTable.Checked
  decide +kernel⟩

theorem residueMap27_valid : residueMap27.Valid := residueMap27_validCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.FastConvolution
open PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.MomentWords PrimePowerAP.NodeMoments

def streamLowMoment (w n offset x : ℕ) :=
  strict (ScalarLayers.trim w n x) fun word =>
    strict (mask (4*w) ((n+3)/4) w) fun lanes =>
      strict ((1 <<< (4*w))-1) fun period =>
        sumWords (fun _ => 1) (fun r =>
          strict (Nat.mod ((word >>> (w*r)) &&& lanes) (period*period)) fun v =>
            (offset+r)*(Nat.mod v period)+4*(v/period)) 4 0

theorem streamLowMoment_eq (w n offset x : ℕ) :
    streamLowMoment w n offset x=lowMoment w n offset x := by
  simp only [streamLowMoment,strict_eq,sumWords_eq,Nat.add_zero,ClassProduct.weighted,one_mul,
    lowMoment,stripe,LaneTools.slice,stats]

def streamDelta (w d n start offset x : ℕ) :=
  strict (cut w (4*n) start x) fun word =>
    strict (mask (4*w) n w) fun lanes =>
      strict (word &&& lanes) fun a =>
        strict ((word >>> w) &&& lanes) fun b =>
          strict ((word >>> (w*2)) &&& lanes) fun c =>
            strict ((word >>> (w*3)) &&& lanes) fun e =>
              strict (a+b+c+e) fun counts =>
                (offset+start)*counts+4*fast d (4*w) counts+(b+2*c+3*e)

theorem streamDelta_eq (w d n start offset x : ℕ) :
    streamDelta w d n start offset x=deltaWord w d n start offset x := by
  simp only [streamDelta,strict_eq,deltaWord,stripe,LaneTools.slice,sum_range_succ,sum_range_zero,
    Nat.mul_zero,Nat.mul_one,Nat.shiftRight_zero,Nat.zero_add,Nat.zero_mul,Nat.one_mul]

def streamSampleWord (w d n start offset x : ℕ) :=
  strict (streamLowMoment w start offset x) fun low =>
    strict (streamDelta w d n start offset x) fun increments =>
      ones (4*w) (n+1)*low+((prefixW (4*w) n increments) <<< (4*w))

theorem streamSampleWord_eq (w d n start offset x : ℕ) :
    streamSampleWord w d n start offset x=NodeMoments.sampleWord w d n start offset x := by
  simp only [streamSampleWord,strict_eq,streamLowMoment_eq,streamDelta_eq,NodeMoments.sampleWord]

def streamWideSamples (w d n start offset x : ℕ) :=
  let l := start/2
  strict (streamLowMoment w l offset (cut w l 0 x)) fun low =>
    strict (streamLowMoment w (start-l) (offset+l) (cut w (start-l) l x)) fun high =>
      ones (4*w) (n+1)*(low+high)+streamSampleWord w d n 0 (offset+start) (cut w (4*n) start x)

theorem streamWideSamples_eq (w d n start offset x : ℕ) :
    streamWideSamples w d n start offset x=wideSamples w d n start offset x := by
  simp only [streamWideSamples,strict_eq,streamLowMoment_eq,streamSampleWord_eq,wideSamples,wideMoment]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density49Certificate : PLift (ErrorBound 49 LogShort.wheel (3185049600/921970495537) (653663680/2263261)) :=
  ⟨by
  have origin : ShiftLimits 49 1385670 276480 8638410 8914890 612809700 28279 (prefixStage1385670.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage1385670 profile1385670 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density49 : ErrorBound 49 LogShort.wheel (3185049600/921970495537) (653663680/2263261) := wheel_density49Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Rank

namespace SourceWheelRank39Details
end SourceWheelRank39Details
open SourceWheelRank39Details

private abbrev SourceWheelRank39Details.smallPrimes : List ℕ := [2, 5, 7, 11]

set_option maxRecDepth 20000 in
private noncomputable def SourceWheelRank39Details.table : {t : ℕ // t = prefixTable 14 770 smallPrimes} := by
  refine ⟨?data,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 20000 in
noncomputable def wheelStage39 : CountStage 39 304250263527210 := by
  let s0 := periodicStage 39 770 79 table.val smallPrimes table.property
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  let s1 := s0.sift 17 23 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s2 := s1.sift 19 37 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s3 := s2.sift 23 17 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s4 := s3.sift 29 35 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s5 := s4.sift 31 34 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s6 := s5.sift 37 19 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s7 := s6.sift 41 20 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s7

end Goldbach.SmallCompositeAP
end

import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources105
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources107
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources11
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources119
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P0S2G15 : TargetPiece 96 (edgeSequence bandLayout1048576 0 2) 245760 16384 :=
  (compactConsecutiveSlice bandLayout1048576 0 2 245760 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1745
    | 1 => savedPage _ _ _ fourValue1048576D12J1746
    | 2 => savedPage _ _ _ fourValue1048576D12J1747
    | 3 => savedPage _ _ _ fourValue1048576D12J1748
    | 4 => savedPage _ _ _ fourValue1048576D12J1749
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P3S2G16 : TargetPiece 96 (edgeSequence bandLayout1048576 3 2) 262144 16384 :=
  (compactConsecutiveSlice bandLayout1048576 3 2 262144 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1749
    | 1 => savedPage _ _ _ fourValue1048576D12J1750
    | 2 => savedPage _ _ _ fourValue1048576D12J1751
    | 3 => savedPage _ _ _ fourValue1048576D12J1752
    | 4 => savedPage _ _ _ fourValue1048576D12J1753
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fastEdges524288_2_1 : {v : ℕ // v=phaseEdges bandLayout524288 2 1} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (fastPhaseEdges_eq _ phaseRoom524288 2 1)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages0Details
end SourceFineAtomPages0Details
open SourceFineAtomPages0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 3943904)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 3943904)) edges0.val (fineLast 6 3943904))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.band0 := storeFineBlock 6 3943904 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 3960288)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 3960288)) edges1.val (fineLast 6 3960288))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.band1 := storeFineBlock 6 3960288 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 3976672)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 3976672)) edges2.val (fineLast 6 3976672))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.band2 := storeFineBlock 6 3976672 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 3993056)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 3993056)) edges3.val (fineLast 6 3993056))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.band3 := storeFineBlock 6 3993056 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages0Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P0 : AtomPage9 0 := finePage9 0 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P0 : GridPage atomGrid15 0 := finePage15 0 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages137Details
end SourceFineAtomPages137Details
open SourceFineAtomPages137Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 12922336)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12922336)) edges0.val (fineLast 6 12922336))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.band0 := storeFineBlock 6 12922336 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 12938720)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12938720)) edges1.val (fineLast 6 12938720))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.band1 := storeFineBlock 6 12938720 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 12955104)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12955104)) edges2.val (fineLast 6 12955104))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.band2 := storeFineBlock 6 12955104 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 12971488)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12971488)) edges3.val (fineLast 6 12971488))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.band3 := storeFineBlock 6 12971488 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages137Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P137 : AtomPage9 137 := finePage9 137 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P137 : GridPage atomGrid15 137 := finePage15 137 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages243Details
end SourceFineAtomPages243Details
open SourceFineAtomPages243Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.edges0 := savedNatural (fineEdgePacket micro1048576 5 19869152)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.flags0 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19869152)) edges0.val (fineLast 5 19869152))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.band0 := storeFineBlock 5 19869152 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.edges1 := savedNatural (fineEdgePacket micro1048576 5 19877344)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.flags1 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19877344)) edges1.val (fineLast 5 19877344))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.band1 := storeFineBlock 5 19877344 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.edges2 := savedNatural (fineEdgePacket micro1048576 5 19885536)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.flags2 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19885536)) edges2.val (fineLast 5 19885536))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.band2 := storeFineBlock 5 19885536 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.edges3 := savedNatural (fineEdgePacket micro1048576 5 19893728)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.flags3 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19893728)) edges3.val (fineLast 5 19893728))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.band3 := storeFineBlock 5 19893728 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.edges4 := savedNatural (fineEdgePacket micro1048576 5 19901920)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.flags4 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19901920)) edges4.val (fineLast 5 19901920))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.band4 := storeFineBlock 5 19901920 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.edges5 := savedNatural (fineEdgePacket micro1048576 5 19910112)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.flags5 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19910112)) edges5.val (fineLast 5 19910112))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.band5 := storeFineBlock 5 19910112 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.edges6 := savedNatural (fineEdgePacket micro1048576 5 19918304)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.flags6 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19918304)) edges6.val (fineLast 5 19918304))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.band6 := storeFineBlock 5 19918304 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.edges7 := savedNatural (fineEdgePacket micro1048576 5 19926496)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.flags7 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19926496)) edges7.val (fineLast 5 19926496))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.band7 := storeFineBlock 5 19926496 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages243Details.words15K7 := storedFineWords 15 band7

noncomputable def fineVerified9P243 : AtomPage9 243 := finePage9 243 (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7)))

noncomputable def fineVerified15P243 : GridPage atomGrid15 243 := finePage15 243 (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7)))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages270Details
end SourceFineAtomPages270Details
open SourceFineAtomPages270Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges0 := savedNatural (fineEdgePacket micro1048576 3 21638624)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags0 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21638624)) edges0.val (fineLast 3 21638624))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band0 := storeFineBlock 3 21638624 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges1 := savedNatural (fineEdgePacket micro1048576 3 21640672)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags1 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21640672)) edges1.val (fineLast 3 21640672))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band1 := storeFineBlock 3 21640672 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges2 := savedNatural (fineEdgePacket micro1048576 3 21642720)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags2 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21642720)) edges2.val (fineLast 3 21642720))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band2 := storeFineBlock 3 21642720 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges3 := savedNatural (fineEdgePacket micro1048576 3 21644768)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags3 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21644768)) edges3.val (fineLast 3 21644768))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band3 := storeFineBlock 3 21644768 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges4 := savedNatural (fineEdgePacket micro1048576 3 21646816)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags4 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21646816)) edges4.val (fineLast 3 21646816))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band4 := storeFineBlock 3 21646816 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges5 := savedNatural (fineEdgePacket micro1048576 3 21648864)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags5 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21648864)) edges5.val (fineLast 3 21648864))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band5 := storeFineBlock 3 21648864 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges6 := savedNatural (fineEdgePacket micro1048576 3 21650912)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags6 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21650912)) edges6.val (fineLast 3 21650912))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band6 := storeFineBlock 3 21650912 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges7 := savedNatural (fineEdgePacket micro1048576 3 21652960)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags7 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21652960)) edges7.val (fineLast 3 21652960))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band7 := storeFineBlock 3 21652960 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K7 := storedFineWords 15 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges8 := savedNatural (fineEdgePacket micro1048576 3 21655008)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags8 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21655008)) edges8.val (fineLast 3 21655008))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band8 := storeFineBlock 3 21655008 edges8 flags8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K8 := storedFineWords 9 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K8 := storedFineWords 15 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges9 := savedNatural (fineEdgePacket micro1048576 3 21657056)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags9 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21657056)) edges9.val (fineLast 3 21657056))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band9 := storeFineBlock 3 21657056 edges9 flags9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K9 := storedFineWords 9 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K9 := storedFineWords 15 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges10 := savedNatural (fineEdgePacket micro1048576 3 21659104)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags10 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21659104)) edges10.val (fineLast 3 21659104))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band10 := storeFineBlock 3 21659104 edges10 flags10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K10 := storedFineWords 9 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K10 := storedFineWords 15 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges11 := savedNatural (fineEdgePacket micro1048576 3 21661152)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags11 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21661152)) edges11.val (fineLast 3 21661152))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band11 := storeFineBlock 3 21661152 edges11 flags11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K11 := storedFineWords 9 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K11 := storedFineWords 15 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges12 := savedNatural (fineEdgePacket micro1048576 3 21663200)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags12 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21663200)) edges12.val (fineLast 3 21663200))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band12 := storeFineBlock 3 21663200 edges12 flags12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K12 := storedFineWords 9 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K12 := storedFineWords 15 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges13 := savedNatural (fineEdgePacket micro1048576 3 21665248)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags13 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21665248)) edges13.val (fineLast 3 21665248))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band13 := storeFineBlock 3 21665248 edges13 flags13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K13 := storedFineWords 9 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K13 := storedFineWords 15 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges14 := savedNatural (fineEdgePacket micro1048576 3 21667296)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags14 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21667296)) edges14.val (fineLast 3 21667296))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band14 := storeFineBlock 3 21667296 edges14 flags14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K14 := storedFineWords 9 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K14 := storedFineWords 15 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges15 := savedNatural (fineEdgePacket micro1048576 3 21669344)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags15 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21669344)) edges15.val (fineLast 3 21669344))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band15 := storeFineBlock 3 21669344 edges15 flags15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K15 := storedFineWords 9 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K15 := storedFineWords 15 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges16 := savedNatural (fineEdgePacket micro1048576 3 21671392)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags16 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21671392)) edges16.val (fineLast 3 21671392))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band16 := storeFineBlock 3 21671392 edges16 flags16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K16 := storedFineWords 9 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K16 := storedFineWords 15 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges17 := savedNatural (fineEdgePacket micro1048576 3 21673440)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags17 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21673440)) edges17.val (fineLast 3 21673440))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band17 := storeFineBlock 3 21673440 edges17 flags17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K17 := storedFineWords 9 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K17 := storedFineWords 15 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges18 := savedNatural (fineEdgePacket micro1048576 3 21675488)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags18 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21675488)) edges18.val (fineLast 3 21675488))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band18 := storeFineBlock 3 21675488 edges18 flags18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K18 := storedFineWords 9 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K18 := storedFineWords 15 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges19 := savedNatural (fineEdgePacket micro1048576 3 21677536)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags19 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21677536)) edges19.val (fineLast 3 21677536))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band19 := storeFineBlock 3 21677536 edges19 flags19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K19 := storedFineWords 9 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K19 := storedFineWords 15 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges20 := savedNatural (fineEdgePacket micro1048576 3 21679584)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags20 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21679584)) edges20.val (fineLast 3 21679584))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band20 := storeFineBlock 3 21679584 edges20 flags20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K20 := storedFineWords 9 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K20 := storedFineWords 15 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges21 := savedNatural (fineEdgePacket micro1048576 3 21681632)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags21 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21681632)) edges21.val (fineLast 3 21681632))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band21 := storeFineBlock 3 21681632 edges21 flags21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K21 := storedFineWords 9 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K21 := storedFineWords 15 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges22 := savedNatural (fineEdgePacket micro1048576 3 21683680)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags22 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21683680)) edges22.val (fineLast 3 21683680))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band22 := storeFineBlock 3 21683680 edges22 flags22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K22 := storedFineWords 9 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K22 := storedFineWords 15 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges23 := savedNatural (fineEdgePacket micro1048576 3 21685728)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags23 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21685728)) edges23.val (fineLast 3 21685728))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band23 := storeFineBlock 3 21685728 edges23 flags23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K23 := storedFineWords 9 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K23 := storedFineWords 15 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges24 := savedNatural (fineEdgePacket micro1048576 3 21687776)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags24 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21687776)) edges24.val (fineLast 3 21687776))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band24 := storeFineBlock 3 21687776 edges24 flags24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K24 := storedFineWords 9 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K24 := storedFineWords 15 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges25 := savedNatural (fineEdgePacket micro1048576 3 21689824)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags25 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21689824)) edges25.val (fineLast 3 21689824))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band25 := storeFineBlock 3 21689824 edges25 flags25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K25 := storedFineWords 9 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K25 := storedFineWords 15 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges26 := savedNatural (fineEdgePacket micro1048576 3 21691872)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags26 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21691872)) edges26.val (fineLast 3 21691872))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band26 := storeFineBlock 3 21691872 edges26 flags26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K26 := storedFineWords 9 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K26 := storedFineWords 15 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges27 := savedNatural (fineEdgePacket micro1048576 3 21693920)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags27 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21693920)) edges27.val (fineLast 3 21693920))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band27 := storeFineBlock 3 21693920 edges27 flags27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K27 := storedFineWords 9 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K27 := storedFineWords 15 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges28 := savedNatural (fineEdgePacket micro1048576 3 21695968)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags28 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21695968)) edges28.val (fineLast 3 21695968))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band28 := storeFineBlock 3 21695968 edges28 flags28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K28 := storedFineWords 9 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K28 := storedFineWords 15 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges29 := savedNatural (fineEdgePacket micro1048576 3 21698016)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags29 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21698016)) edges29.val (fineLast 3 21698016))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band29 := storeFineBlock 3 21698016 edges29 flags29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K29 := storedFineWords 9 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K29 := storedFineWords 15 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges30 := savedNatural (fineEdgePacket micro1048576 3 21700064)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags30 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21700064)) edges30.val (fineLast 3 21700064))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band30 := storeFineBlock 3 21700064 edges30 flags30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K30 := storedFineWords 9 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K30 := storedFineWords 15 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.edges31 := savedNatural (fineEdgePacket micro1048576 3 21702112)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.flags31 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21702112)) edges31.val (fineLast 3 21702112))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.band31 := storeFineBlock 3 21702112 edges31 flags31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words9K31 := storedFineWords 9 band31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages270Details.words15K31 := storedFineWords 15 band31

noncomputable def fineVerified9P270 : AtomPage9 270 := finePage9 270 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K16 words9K17) (joinFineWords words9K18 words9K19)) (joinFineWords (joinFineWords words9K20 words9K21) (joinFineWords words9K22 words9K23))) (joinFineWords (joinFineWords (joinFineWords words9K24 words9K25) (joinFineWords words9K26 words9K27)) (joinFineWords (joinFineWords words9K28 words9K29) (joinFineWords words9K30 words9K31)))))

noncomputable def fineVerified15P270 : GridPage atomGrid15 270 := finePage15 270 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K16 words15K17) (joinFineWords words15K18 words15K19)) (joinFineWords (joinFineWords words15K20 words15K21) (joinFineWords words15K22 words15K23))) (joinFineWords (joinFineWords (joinFineWords words15K24 words15K25) (joinFineWords words15K26 words15K27)) (joinFineWords (joinFineWords words15K28 words15K29) (joinFineWords words15K30 words15K31)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages271Details
end SourceFineAtomPages271Details
open SourceFineAtomPages271Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges0 : {v : ℕ // v=fineEdgePacket micro1048576 3 21704160} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags0 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21704160)) edges0.val (fineLast 3 21704160)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape0Certificate : PLift (fineEdgeCheck micro1048576 3 21704160=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape0 : fineEdgeCheck micro1048576 3 21704160=true := SourceFineAtomPages271Details.shape0Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band0 := fineFlagBlock 3 21704160 edges0 flags0 shape0 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K0 : {v : ℕ // v=forcedProjection 9 band0} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K0 : FinePageWords 9 3 21704160 :=
  fineProjectedWords (by decide) (by decide) (by decide) band0 shape0 (by decide +kernel) counts9K0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K0 : {v : ℕ // v=forcedProjection 15 band0} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K0 : FinePageWords 15 3 21704160 :=
  fineProjectedWords (by decide) (by decide) (by decide) band0 shape0 (by decide +kernel) counts15K0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges1 : {v : ℕ // v=fineEdgePacket micro1048576 3 21706208} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags1 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21706208)) edges1.val (fineLast 3 21706208)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape1Certificate : PLift (fineEdgeCheck micro1048576 3 21706208=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape1 : fineEdgeCheck micro1048576 3 21706208=true := SourceFineAtomPages271Details.shape1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band1 := fineFlagBlock 3 21706208 edges1 flags1 shape1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K1 : {v : ℕ // v=forcedProjection 9 band1} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K1 : FinePageWords 9 3 21706208 :=
  fineProjectedWords (by decide) (by decide) (by decide) band1 shape1 (by decide +kernel) counts9K1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K1 : {v : ℕ // v=forcedProjection 15 band1} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K1 : FinePageWords 15 3 21706208 :=
  fineProjectedWords (by decide) (by decide) (by decide) band1 shape1 (by decide +kernel) counts15K1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges2 : {v : ℕ // v=fineEdgePacket micro1048576 3 21708256} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags2 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21708256)) edges2.val (fineLast 3 21708256)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape2Certificate : PLift (fineEdgeCheck micro1048576 3 21708256=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape2 : fineEdgeCheck micro1048576 3 21708256=true := SourceFineAtomPages271Details.shape2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band2 := fineFlagBlock 3 21708256 edges2 flags2 shape2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K2 : {v : ℕ // v=forcedProjection 9 band2} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K2 : FinePageWords 9 3 21708256 :=
  fineProjectedWords (by decide) (by decide) (by decide) band2 shape2 (by decide +kernel) counts9K2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K2 : {v : ℕ // v=forcedProjection 15 band2} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K2 : FinePageWords 15 3 21708256 :=
  fineProjectedWords (by decide) (by decide) (by decide) band2 shape2 (by decide +kernel) counts15K2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges3 : {v : ℕ // v=fineEdgePacket micro1048576 3 21710304} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags3 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21710304)) edges3.val (fineLast 3 21710304)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape3Certificate : PLift (fineEdgeCheck micro1048576 3 21710304=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape3 : fineEdgeCheck micro1048576 3 21710304=true := SourceFineAtomPages271Details.shape3Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band3 := fineFlagBlock 3 21710304 edges3 flags3 shape3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K3 : {v : ℕ // v=forcedProjection 9 band3} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K3 : FinePageWords 9 3 21710304 :=
  fineProjectedWords (by decide) (by decide) (by decide) band3 shape3 (by decide +kernel) counts9K3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K3 : {v : ℕ // v=forcedProjection 15 band3} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K3 : FinePageWords 15 3 21710304 :=
  fineProjectedWords (by decide) (by decide) (by decide) band3 shape3 (by decide +kernel) counts15K3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges4 : {v : ℕ // v=fineEdgePacket micro1048576 3 21712352} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags4 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21712352)) edges4.val (fineLast 3 21712352)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape4Certificate : PLift (fineEdgeCheck micro1048576 3 21712352=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape4 : fineEdgeCheck micro1048576 3 21712352=true := SourceFineAtomPages271Details.shape4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band4 := fineFlagBlock 3 21712352 edges4 flags4 shape4 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K4 : {v : ℕ // v=forcedProjection 9 band4} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K4 : FinePageWords 9 3 21712352 :=
  fineProjectedWords (by decide) (by decide) (by decide) band4 shape4 (by decide +kernel) counts9K4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K4 : {v : ℕ // v=forcedProjection 15 band4} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K4 : FinePageWords 15 3 21712352 :=
  fineProjectedWords (by decide) (by decide) (by decide) band4 shape4 (by decide +kernel) counts15K4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges5 : {v : ℕ // v=fineEdgePacket micro1048576 3 21714400} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags5 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21714400)) edges5.val (fineLast 3 21714400)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape5Certificate : PLift (fineEdgeCheck micro1048576 3 21714400=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape5 : fineEdgeCheck micro1048576 3 21714400=true := SourceFineAtomPages271Details.shape5Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band5 := fineFlagBlock 3 21714400 edges5 flags5 shape5 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K5 : {v : ℕ // v=forcedProjection 9 band5} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K5 : FinePageWords 9 3 21714400 :=
  fineProjectedWords (by decide) (by decide) (by decide) band5 shape5 (by decide +kernel) counts9K5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K5 : {v : ℕ // v=forcedProjection 15 band5} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K5 : FinePageWords 15 3 21714400 :=
  fineProjectedWords (by decide) (by decide) (by decide) band5 shape5 (by decide +kernel) counts15K5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges6 : {v : ℕ // v=fineEdgePacket micro1048576 3 21716448} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags6 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21716448)) edges6.val (fineLast 3 21716448)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape6Certificate : PLift (fineEdgeCheck micro1048576 3 21716448=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape6 : fineEdgeCheck micro1048576 3 21716448=true := SourceFineAtomPages271Details.shape6Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band6 := fineFlagBlock 3 21716448 edges6 flags6 shape6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K6 : {v : ℕ // v=forcedProjection 9 band6} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K6 : FinePageWords 9 3 21716448 :=
  fineProjectedWords (by decide) (by decide) (by decide) band6 shape6 (by decide +kernel) counts9K6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K6 : {v : ℕ // v=forcedProjection 15 band6} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K6 : FinePageWords 15 3 21716448 :=
  fineProjectedWords (by decide) (by decide) (by decide) band6 shape6 (by decide +kernel) counts15K6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges7 : {v : ℕ // v=fineEdgePacket micro1048576 3 21718496} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags7 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21718496)) edges7.val (fineLast 3 21718496)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape7Certificate : PLift (fineEdgeCheck micro1048576 3 21718496=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape7 : fineEdgeCheck micro1048576 3 21718496=true := SourceFineAtomPages271Details.shape7Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band7 := fineFlagBlock 3 21718496 edges7 flags7 shape7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K7 : {v : ℕ // v=forcedProjection 9 band7} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K7 : FinePageWords 9 3 21718496 :=
  fineProjectedWords (by decide) (by decide) (by decide) band7 shape7 (by decide +kernel) counts9K7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K7 : {v : ℕ // v=forcedProjection 15 band7} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K7 : FinePageWords 15 3 21718496 :=
  fineProjectedWords (by decide) (by decide) (by decide) band7 shape7 (by decide +kernel) counts15K7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges8 : {v : ℕ // v=fineEdgePacket micro1048576 3 21720544} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags8 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21720544)) edges8.val (fineLast 3 21720544)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape8Certificate : PLift (fineEdgeCheck micro1048576 3 21720544=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape8 : fineEdgeCheck micro1048576 3 21720544=true := SourceFineAtomPages271Details.shape8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band8 := fineFlagBlock 3 21720544 edges8 flags8 shape8 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K8 : {v : ℕ // v=forcedProjection 9 band8} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K8 : FinePageWords 9 3 21720544 :=
  fineProjectedWords (by decide) (by decide) (by decide) band8 shape8 (by decide +kernel) counts9K8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K8 : {v : ℕ // v=forcedProjection 15 band8} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K8 : FinePageWords 15 3 21720544 :=
  fineProjectedWords (by decide) (by decide) (by decide) band8 shape8 (by decide +kernel) counts15K8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges9 : {v : ℕ // v=fineEdgePacket micro1048576 3 21722592} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags9 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21722592)) edges9.val (fineLast 3 21722592)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape9Certificate : PLift (fineEdgeCheck micro1048576 3 21722592=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape9 : fineEdgeCheck micro1048576 3 21722592=true := SourceFineAtomPages271Details.shape9Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band9 := fineFlagBlock 3 21722592 edges9 flags9 shape9 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K9 : {v : ℕ // v=forcedProjection 9 band9} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K9 : FinePageWords 9 3 21722592 :=
  fineProjectedWords (by decide) (by decide) (by decide) band9 shape9 (by decide +kernel) counts9K9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K9 : {v : ℕ // v=forcedProjection 15 band9} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K9 : FinePageWords 15 3 21722592 :=
  fineProjectedWords (by decide) (by decide) (by decide) band9 shape9 (by decide +kernel) counts15K9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges10 : {v : ℕ // v=fineEdgePacket micro1048576 3 21724640} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags10 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21724640)) edges10.val (fineLast 3 21724640)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape10Certificate : PLift (fineEdgeCheck micro1048576 3 21724640=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape10 : fineEdgeCheck micro1048576 3 21724640=true := SourceFineAtomPages271Details.shape10Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band10 := fineFlagBlock 3 21724640 edges10 flags10 shape10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K10 : {v : ℕ // v=forcedProjection 9 band10} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K10 : FinePageWords 9 3 21724640 :=
  fineProjectedWords (by decide) (by decide) (by decide) band10 shape10 (by decide +kernel) counts9K10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K10 : {v : ℕ // v=forcedProjection 15 band10} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K10 : FinePageWords 15 3 21724640 :=
  fineProjectedWords (by decide) (by decide) (by decide) band10 shape10 (by decide +kernel) counts15K10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges11 : {v : ℕ // v=fineEdgePacket micro1048576 3 21726688} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags11 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21726688)) edges11.val (fineLast 3 21726688)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape11Certificate : PLift (fineEdgeCheck micro1048576 3 21726688=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape11 : fineEdgeCheck micro1048576 3 21726688=true := SourceFineAtomPages271Details.shape11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band11 := fineFlagBlock 3 21726688 edges11 flags11 shape11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K11 : {v : ℕ // v=forcedProjection 9 band11} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K11 : FinePageWords 9 3 21726688 :=
  fineProjectedWords (by decide) (by decide) (by decide) band11 shape11 (by decide +kernel) counts9K11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K11 : {v : ℕ // v=forcedProjection 15 band11} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K11 : FinePageWords 15 3 21726688 :=
  fineProjectedWords (by decide) (by decide) (by decide) band11 shape11 (by decide +kernel) counts15K11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.edges12 : {v : ℕ // v=fineEdgePacket micro1048576 3 21728736} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.flags12 : {v : ℕ // v=flagWord 11 (fineWidth (fineLast 3 21728736)) edges12.val (fineLast 3 21728736)} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape12Certificate : PLift (fineEdgeCheck micro1048576 3 21728736=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape12 : fineEdgeCheck micro1048576 3 21728736=true := SourceFineAtomPages271Details.shape12Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.band12 := fineFlagBlock 3 21728736 edges12 flags12 shape12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts9K12 : {v : ℕ // v=forcedProjection 9 band12} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words9K12 : FinePageWords 9 3 21728736 :=
  fineProjectedWords (by decide) (by decide) (by decide) band12 shape12 (by decide +kernel) counts9K12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.counts15K12 : {v : ℕ // v=forcedProjection 15 band12} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.words15K12 : FinePageWords 15 3 21728736 :=
  fineProjectedWords (by decide) (by decide) (by decide) band12 shape12 (by decide +kernel) counts15K12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape13Certificate : PLift (fineEdgeCheck micro1048576 3 21730784=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape13 : fineEdgeCheck micro1048576 3 21730784=true := SourceFineAtomPages271Details.shape13Certificate.down

private def SourceFineAtomPages271Details.words9K13 : FinePageWords 9 3 21730784 := emptyFineWords (by decide) shape13

private def SourceFineAtomPages271Details.words15K13 : FinePageWords 15 3 21730784 := emptyFineWords (by decide) shape13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape14Certificate : PLift (fineEdgeCheck micro1048576 3 21732832=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape14 : fineEdgeCheck micro1048576 3 21732832=true := SourceFineAtomPages271Details.shape14Certificate.down

private def SourceFineAtomPages271Details.words9K14 : FinePageWords 9 3 21732832 := emptyFineWords (by decide) shape14

private def SourceFineAtomPages271Details.words15K14 : FinePageWords 15 3 21732832 := emptyFineWords (by decide) shape14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape15Certificate : PLift (fineEdgeCheck micro1048576 3 21734880=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape15 : fineEdgeCheck micro1048576 3 21734880=true := SourceFineAtomPages271Details.shape15Certificate.down

private def SourceFineAtomPages271Details.words9K15 : FinePageWords 9 3 21734880 := emptyFineWords (by decide) shape15

private def SourceFineAtomPages271Details.words15K15 : FinePageWords 15 3 21734880 := emptyFineWords (by decide) shape15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape16Certificate : PLift (fineEdgeCheck micro1048576 3 21736928=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape16 : fineEdgeCheck micro1048576 3 21736928=true := SourceFineAtomPages271Details.shape16Certificate.down

private def SourceFineAtomPages271Details.words9K16 : FinePageWords 9 3 21736928 := emptyFineWords (by decide) shape16

private def SourceFineAtomPages271Details.words15K16 : FinePageWords 15 3 21736928 := emptyFineWords (by decide) shape16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape17Certificate : PLift (fineEdgeCheck micro1048576 3 21738976=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape17 : fineEdgeCheck micro1048576 3 21738976=true := SourceFineAtomPages271Details.shape17Certificate.down

private def SourceFineAtomPages271Details.words9K17 : FinePageWords 9 3 21738976 := emptyFineWords (by decide) shape17

private def SourceFineAtomPages271Details.words15K17 : FinePageWords 15 3 21738976 := emptyFineWords (by decide) shape17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape18Certificate : PLift (fineEdgeCheck micro1048576 3 21741024=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape18 : fineEdgeCheck micro1048576 3 21741024=true := SourceFineAtomPages271Details.shape18Certificate.down

private def SourceFineAtomPages271Details.words9K18 : FinePageWords 9 3 21741024 := emptyFineWords (by decide) shape18

private def SourceFineAtomPages271Details.words15K18 : FinePageWords 15 3 21741024 := emptyFineWords (by decide) shape18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape19Certificate : PLift (fineEdgeCheck micro1048576 3 21743072=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape19 : fineEdgeCheck micro1048576 3 21743072=true := SourceFineAtomPages271Details.shape19Certificate.down

private def SourceFineAtomPages271Details.words9K19 : FinePageWords 9 3 21743072 := emptyFineWords (by decide) shape19

private def SourceFineAtomPages271Details.words15K19 : FinePageWords 15 3 21743072 := emptyFineWords (by decide) shape19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape20Certificate : PLift (fineEdgeCheck micro1048576 3 21745120=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape20 : fineEdgeCheck micro1048576 3 21745120=true := SourceFineAtomPages271Details.shape20Certificate.down

private def SourceFineAtomPages271Details.words9K20 : FinePageWords 9 3 21745120 := emptyFineWords (by decide) shape20

private def SourceFineAtomPages271Details.words15K20 : FinePageWords 15 3 21745120 := emptyFineWords (by decide) shape20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape21Certificate : PLift (fineEdgeCheck micro1048576 3 21747168=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape21 : fineEdgeCheck micro1048576 3 21747168=true := SourceFineAtomPages271Details.shape21Certificate.down

private def SourceFineAtomPages271Details.words9K21 : FinePageWords 9 3 21747168 := emptyFineWords (by decide) shape21

private def SourceFineAtomPages271Details.words15K21 : FinePageWords 15 3 21747168 := emptyFineWords (by decide) shape21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape22Certificate : PLift (fineEdgeCheck micro1048576 3 21749216=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape22 : fineEdgeCheck micro1048576 3 21749216=true := SourceFineAtomPages271Details.shape22Certificate.down

private def SourceFineAtomPages271Details.words9K22 : FinePageWords 9 3 21749216 := emptyFineWords (by decide) shape22

private def SourceFineAtomPages271Details.words15K22 : FinePageWords 15 3 21749216 := emptyFineWords (by decide) shape22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape23Certificate : PLift (fineEdgeCheck micro1048576 3 21751264=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape23 : fineEdgeCheck micro1048576 3 21751264=true := SourceFineAtomPages271Details.shape23Certificate.down

private def SourceFineAtomPages271Details.words9K23 : FinePageWords 9 3 21751264 := emptyFineWords (by decide) shape23

private def SourceFineAtomPages271Details.words15K23 : FinePageWords 15 3 21751264 := emptyFineWords (by decide) shape23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape24Certificate : PLift (fineEdgeCheck micro1048576 3 21753312=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape24 : fineEdgeCheck micro1048576 3 21753312=true := SourceFineAtomPages271Details.shape24Certificate.down

private def SourceFineAtomPages271Details.words9K24 : FinePageWords 9 3 21753312 := emptyFineWords (by decide) shape24

private def SourceFineAtomPages271Details.words15K24 : FinePageWords 15 3 21753312 := emptyFineWords (by decide) shape24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape25Certificate : PLift (fineEdgeCheck micro1048576 3 21755360=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape25 : fineEdgeCheck micro1048576 3 21755360=true := SourceFineAtomPages271Details.shape25Certificate.down

private def SourceFineAtomPages271Details.words9K25 : FinePageWords 9 3 21755360 := emptyFineWords (by decide) shape25

private def SourceFineAtomPages271Details.words15K25 : FinePageWords 15 3 21755360 := emptyFineWords (by decide) shape25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape26Certificate : PLift (fineEdgeCheck micro1048576 3 21757408=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape26 : fineEdgeCheck micro1048576 3 21757408=true := SourceFineAtomPages271Details.shape26Certificate.down

private def SourceFineAtomPages271Details.words9K26 : FinePageWords 9 3 21757408 := emptyFineWords (by decide) shape26

private def SourceFineAtomPages271Details.words15K26 : FinePageWords 15 3 21757408 := emptyFineWords (by decide) shape26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape27Certificate : PLift (fineEdgeCheck micro1048576 3 21759456=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape27 : fineEdgeCheck micro1048576 3 21759456=true := SourceFineAtomPages271Details.shape27Certificate.down

private def SourceFineAtomPages271Details.words9K27 : FinePageWords 9 3 21759456 := emptyFineWords (by decide) shape27

private def SourceFineAtomPages271Details.words15K27 : FinePageWords 15 3 21759456 := emptyFineWords (by decide) shape27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape28Certificate : PLift (fineEdgeCheck micro1048576 3 21761504=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape28 : fineEdgeCheck micro1048576 3 21761504=true := SourceFineAtomPages271Details.shape28Certificate.down

private def SourceFineAtomPages271Details.words9K28 : FinePageWords 9 3 21761504 := emptyFineWords (by decide) shape28

private def SourceFineAtomPages271Details.words15K28 : FinePageWords 15 3 21761504 := emptyFineWords (by decide) shape28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape29Certificate : PLift (fineEdgeCheck micro1048576 3 21763552=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape29 : fineEdgeCheck micro1048576 3 21763552=true := SourceFineAtomPages271Details.shape29Certificate.down

private def SourceFineAtomPages271Details.words9K29 : FinePageWords 9 3 21763552 := emptyFineWords (by decide) shape29

private def SourceFineAtomPages271Details.words15K29 : FinePageWords 15 3 21763552 := emptyFineWords (by decide) shape29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape30Certificate : PLift (fineEdgeCheck micro1048576 3 21765600=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape30 : fineEdgeCheck micro1048576 3 21765600=true := SourceFineAtomPages271Details.shape30Certificate.down

private def SourceFineAtomPages271Details.words9K30 : FinePageWords 9 3 21765600 := emptyFineWords (by decide) shape30

private def SourceFineAtomPages271Details.words15K30 : FinePageWords 15 3 21765600 := emptyFineWords (by decide) shape30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages271Details.shape31Certificate : PLift (fineEdgeCheck micro1048576 3 21767648=true) :=
  ⟨by decide +kernel⟩

private theorem SourceFineAtomPages271Details.shape31 : fineEdgeCheck micro1048576 3 21767648=true := SourceFineAtomPages271Details.shape31Certificate.down

private def SourceFineAtomPages271Details.words9K31 : FinePageWords 9 3 21767648 := emptyFineWords (by decide) shape31

private def SourceFineAtomPages271Details.words15K31 : FinePageWords 15 3 21767648 := emptyFineWords (by decide) shape31

noncomputable def fineVerified9P271 : AtomPage9 271 := finePage9 271 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K16 words9K17) (joinFineWords words9K18 words9K19)) (joinFineWords (joinFineWords words9K20 words9K21) (joinFineWords words9K22 words9K23))) (joinFineWords (joinFineWords (joinFineWords words9K24 words9K25) (joinFineWords words9K26 words9K27)) (joinFineWords (joinFineWords words9K28 words9K29) (joinFineWords words9K30 words9K31)))))

noncomputable def fineVerified15P271 : GridPage atomGrid15 271 := finePage15 271 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K16 words15K17) (joinFineWords words15K18 words15K19)) (joinFineWords (joinFineWords words15K20 words15K21) (joinFineWords words15K22 words15K23))) (joinFineWords (joinFineWords (joinFineWords words15K24 words15K25) (joinFineWords words15K26 words15K27)) (joinFineWords (joinFineWords words15K28 words15K29) (joinFineWords words15K30 words15K31)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages9Details
end SourceFineAtomPages9Details
open SourceFineAtomPages9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 4533728)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4533728)) edges0.val (fineLast 6 4533728))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.band0 := storeFineBlock 6 4533728 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 4550112)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4550112)) edges1.val (fineLast 6 4550112))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.band1 := storeFineBlock 6 4550112 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 4566496)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4566496)) edges2.val (fineLast 6 4566496))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.band2 := storeFineBlock 6 4566496 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 4582880)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4582880)) edges3.val (fineLast 6 4582880))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.band3 := storeFineBlock 6 4582880 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages9Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P9 : AtomPage9 9 := finePage9 9 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P9 : GridPage atomGrid15 9 := finePage15 9 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset Polynomial PrimePowerAP PrimePowerAP.Cyclic PrimePowerAP.Edges PrimePowerAP.BinTransfer
open PrimePowerAP.WordOps PrimePowerAP.Packing PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers

noncomputable def fineAtomCount (q a i : ℕ) := count q (10^9) (logBin 1048576) 1 a (atomBase9+i)

structure FineResidueColumn (q a p d : ℕ) where
  data : ℕ
  correct : data=packed 26 (65536*2^d) (fun i => fineAtomCount q a (65536*p+i))

def fineColumn9 {p a : ℕ} (v : AtomPage9 p) (ha : a < 9) : FineResidueColumn 9 a p 0 :=
  ⟨pageColumn9 v a,by simpa only [pow_zero,mul_one,fineAtomCount,pageStart9,Nat.add_assoc] using pageColumn9_eq v ha⟩

def fineColumn15 {p a : ℕ} (v : GridPage atomGrid15 p) (ha : a < 15) : FineResidueColumn 15 a p 0 := by
  refine ⟨gridColumn v 26 a,?_⟩
  rw [gridColumn_eq v ha (by decide) (by decide)]
  apply pack_congr
  intro i _
  change count 15 (10^9) (logBin 1048576) 1 a (atomBase9+65536*p+i)=_
  rw [Nat.add_assoc]
  rfl

def FineResidueColumn.join {q a p d : ℕ} (l : FineResidueColumn q a p d)
    (r : FineResidueColumn q a (p+2^d) d) : FineResidueColumn q a p (d+1) where
  data := l.data+(r.data <<< (26*(65536*2^d)))
  correct := by
    let n := 65536*2^d
    let f := fun i => fineAtomCount q a (65536*p+i)
    have left : l.data=packed 26 n f := l.correct
    have right : r.data=packed 26 n (fun i => f (n+i)) := by
      rw [r.correct]
      apply pack_congr
      intro i _
      dsimp only [f,n]
      rw [Nat.mul_add,Nat.add_assoc]
    have size : 65536*2^(d+1)=n+n := by dsimp only [n]; rw [pow_succ,Nat.mul_two,Nat.mul_add]
    rw [left,right,size,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm (packed 26 n (fun i => f (n+i)))]
    exact (Packing.split (2^26) n n f).symm

def FineResidueColumn.memo {q a p d : ℕ} (v : FineResidueColumn q a p d)
    (s : {n : ℕ // n=v.data}) : FineResidueColumn q a p d := ⟨s.val,s.property.trans v.correct⟩

namespace SourceFineResidueColumnsDetails
end SourceFineResidueColumnsDetails
open SourceFineResidueColumnsDetails

private theorem SourceFineResidueColumnsDetails.fineAtomZero (q a i : ℕ) (h : atomCap9 < atomBase9+i) : fineAtomCount q a i=0 :=
  atom_count_after_cap (atom_cap9_eq.trans_lt h)

def FineResidueColumn.empty (q a p d : ℕ) (past : 272 ≤ p) : FineResidueColumn q a p d where
  data := 0
  correct := by
    unfold packed word
    symm
    apply sum_eq_zero
    intro i _
    change fineAtomCount q a (65536*p+i)*(2^26)^i=0
    rw [fineAtomZero q a _ (by unfold atomCap9 atomBase9; omega),zero_mul]

theorem FineResidueColumn.evaluation {q a : ℕ} (v : FineResidueColumn q a 0 9) (f : ℕ[X])
    (matchCoeff : ∀ i, f.coeff i=fineAtomCount q a i) : v.data=f.eval (2^26) := by
  have vanish (i : ℕ) (hi : 65536*2^9 ≤ i) : f.coeff i=0 := by
    rw [matchCoeff,fineAtomZero q a i (by unfold atomCap9 atomBase9; omega)]
  rw [v.correct,eval_of_vanish _ _ _ vanish]
  simp only [Nat.mul_zero,Nat.zero_add,packed]
  exact congrArg (word (2^26) _) (funext matchCoeff).symm

theorem FineResidueColumn.exact9 {c : ℕ} (v : FineResidueColumn 9 (res 9 c) 0 9) (hc : c < 6) :
    Exact 26 (span9 1) (refinedPoly9 1 c) (trim 26 (span9 1) v.data) := by
  have eqn := v.evaluation (refinedPoly9 1 c) (fun i => by simpa only [fineAtomCount,one_mul] using refinedPoly9_coeff hc 1 i)
  rw [trim_eq,eqn]
  rfl

theorem FineResidueColumn.exact15 {c : ℕ} (v : FineResidueColumn 15 (SortedRows.grid15.group.residue c) 0 9)
    (hc : c < SortedRows.grid15.group.count) : Exact 26 (SortedRows.gridSpan SortedRows.grid15 1)
      (SortedRows.P SortedRows.grid15 1 c) (trim 26 (SortedRows.gridSpan SortedRows.grid15 1) v.data) := by
  have eqn := v.evaluation (SortedRows.P SortedRows.grid15 1 c) (fun i => by
    simpa only [fineAtomCount,one_mul,show SortedRows.grid15.base=atomBase9 from rfl]
      using SortedRows.grid_coeff SortedRows.grid15 hc 1 i)
  rw [trim_eq,eqn]
  rfl

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceGeometryTable524288P0S2Details
end SourceGeometryTable524288P0S2Details
open SourceGeometryTable524288P0S2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P0S2Details.original : GeometryColumns 170731 (fun i => phaseLower bandLayout524288 0 2 (0+i)) (fun i => phaseStop bandLayout524288 0 2 (0+i)) :=
  phaseGeometry _ phaseRoom524288 0 2 0 170731 (by decide) inlineEdges524288P0S2.property (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P0S2Details.numlower : {v : ℕ // v=original.lower} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P0S2Details.numstop : {v : ℕ // v=original.stop} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P0S2Details.numroot : {v : ℕ // v=original.root} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

noncomputable def geo524288_0_2 : GeometryColumns 170731 (phaseLower bandLayout524288 0 2) (phaseStop bandLayout524288 0 2) := RegionSpec.atZero (original.memo numlower numstop numroot)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10240 : AtomSource grid35 6 10240 :=
  storeProjection grid35 CommonBands.hb20480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10304 : AtomSource grid35 6 10304 :=
  storeProjection grid35 CommonBands.hb20608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10368 : AtomSource grid35 6 10368 :=
  storeProjection grid35 CommonBands.hb20736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10432 : AtomSource grid35 6 10432 :=
  storeProjection grid35 CommonBands.hb20864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10496 : AtomSource grid35 6 10496 :=
  storeProjection grid35 CommonBands.hb20992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10560 : AtomSource grid35 6 10560 :=
  storeProjection grid35 CommonBands.hb21120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10624 : AtomSource grid35 6 10624 :=
  storeProjection grid35 CommonBands.hb21248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10688 : AtomSource grid35 6 10688 :=
  storeProjection grid35 CommonBands.hb21376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10688 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16288 : AtomSource grid35 5 16288 :=
  storeProjection grid35 CommonBands.hb32576k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16320 : AtomSource grid35 5 16320 :=
  storeProjection grid35 CommonBands.hb32640k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16352 : AtomSource grid35 5 16352 :=
  storeProjection grid35 CommonBands.hb32704k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16384 : AtomSource grid35 4 16384 :=
  storeProjection grid35 CommonBands.hb32768k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16400 : AtomSource grid35 4 16400 :=
  storeProjection grid35 CommonBands.hb32800k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16416 : AtomSource grid35 4 16416 :=
  storeProjection grid35 CommonBands.hb32832k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16432 : AtomSource grid35 4 16432 :=
  storeProjection grid35 CommonBands.hb32864k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16448 : AtomSource grid35 4 16448 :=
  storeProjection grid35 CommonBands.hb32896k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16448 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2048 : AtomSource grid35 6 2048 :=
  storeProjection grid35 CommonBands.hb4096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2112 : AtomSource grid35 6 2112 :=
  storeProjection grid35 CommonBands.hb4224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2176 : AtomSource grid35 6 2176 :=
  storeProjection grid35 CommonBands.hb4352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2240 : AtomSource grid35 6 2240 :=
  storeProjection grid35 CommonBands.hb4480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2304 : AtomSource grid35 6 2304 :=
  storeProjection grid35 CommonBands.hb4608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2368 : AtomSource grid35 6 2368 :=
  storeProjection grid35 CommonBands.hb4736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2432 : AtomSource grid35 6 2432 :=
  storeProjection grid35 CommonBands.hb4864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2496 : AtomSource grid35 6 2496 :=
  storeProjection grid35 CommonBands.hb4992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2496 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def residueMap21 : ResidueTable 21 :=
  ⟨12,0x141311100d0b0a0805040201,0xb0aff0908ffff07ff0605ff04ffff0302ff0100ff,0x60809040a01070203050b010006070809020304050b0a0201000306070405080b0a09030709000a0605010b020408040201050003080b060a09070503070109000b020a0408060608040a020b00090107030507090a060b080300050102040804020b0105060a00090703090a0b0805040706030001020a0b050403020908070600010b05030207010a0409080600,by decide,by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def residueMap21_validCertificate : PLift (residueMap21.Valid) :=
  ⟨by
  apply residueMap21.valid_of_checked
  unfold ResidueTable.Checked
  decide +kernel⟩

theorem residueMap21_valid : residueMap21.Valid := residueMap21_validCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

abbrev density39 : ℚ := 44144787456000/(304250263527210*24)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density21Certificate : PLift (ErrorBound 21 LogShort.wheel (1592524800/131710070791) (61726816/323323)) :=
  ⟨by
  have origin : ShiftLimits 21 461890 138240 2287500 2425740 57868890 373911 (prefixStage461890.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage461890 profile461890 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density21 : ErrorBound 21 LogShort.wheel (1592524800/131710070791) (61726816/323323) := wheel_density21Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density39Certificate : PLift (ErrorBound 39 LogShort.wheel (796262400/131710070791) (66959264/323323)) :=
  ⟨by
  have origin : ShiftLimits 39 248710 69120 1196110 1265230 62774310 70149 (prefixStage248710.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage248710 profile248710 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density39 : ErrorBound 39 LogShort.wheel (796262400/131710070791) (66959264/323323) := wheel_density39Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Rank

namespace SourceWheelRank27Details
end SourceWheelRank27Details
open SourceWheelRank27Details

private abbrev SourceWheelRank27Details.smallPrimes : List ℕ := [2, 5, 7, 11, 13]

set_option maxRecDepth 20000 in
private noncomputable def SourceWheelRank27Details.table : {t : ℕ // t = prefixTable 14 10010 smallPrimes} := by
  refine ⟨?data,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 20000 in
noncomputable def wheelStage27 : CountStage 27 2738252371744890 := by
  let s0 := periodicStage 27 10010 1483 table.val smallPrimes table.property
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  let s1 := s0.sift 17 8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s2 := s1.sift 19 10 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s3 := s2.sift 23 20 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s4 := s3.sift 29 14 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s5 := s4.sift 31 7 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s6 := s5.sift 37 19 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s7 := s6.sift 41 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s7

end Goldbach.SmallCompositeAP
end

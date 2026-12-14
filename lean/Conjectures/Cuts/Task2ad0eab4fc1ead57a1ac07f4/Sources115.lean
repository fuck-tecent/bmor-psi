import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources103
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources105
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources106
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources107
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources108
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources11
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fastEdges1048576_3_1 : {v : ℕ // v=phaseEdges bandLayout1048576 3 1} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (fastPhaseEdges_eq _ phaseRoom1048576 3 1)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages112Details
end SourceFineAtomPages112Details
open SourceFineAtomPages112Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 11283936)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11283936)) edges0.val (fineLast 6 11283936))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.band0 := storeFineBlock 6 11283936 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 11300320)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11300320)) edges1.val (fineLast 6 11300320))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.band1 := storeFineBlock 6 11300320 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 11316704)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11316704)) edges2.val (fineLast 6 11316704))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.band2 := storeFineBlock 6 11316704 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 11333088)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11333088)) edges3.val (fineLast 6 11333088))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.band3 := storeFineBlock 6 11333088 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages112Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P112 : AtomPage9 112 := finePage9 112 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P112 : GridPage atomGrid15 112 := finePage15 112 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages14Details
end SourceFineAtomPages14Details
open SourceFineAtomPages14Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 4861408)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4861408)) edges0.val (fineLast 6 4861408))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.band0 := storeFineBlock 6 4861408 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 4877792)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4877792)) edges1.val (fineLast 6 4877792))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.band1 := storeFineBlock 6 4877792 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 4894176)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4894176)) edges2.val (fineLast 6 4894176))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.band2 := storeFineBlock 6 4894176 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 4910560)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4910560)) edges3.val (fineLast 6 4910560))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.band3 := storeFineBlock 6 4910560 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages14Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P14 : AtomPage9 14 := finePage9 14 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P14 : GridPage atomGrid15 14 := finePage15 14 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages145Details
end SourceFineAtomPages145Details
open SourceFineAtomPages145Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 13446624)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13446624)) edges0.val (fineLast 6 13446624))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.band0 := storeFineBlock 6 13446624 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 13463008)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13463008)) edges1.val (fineLast 6 13463008))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.band1 := storeFineBlock 6 13463008 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 13479392)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13479392)) edges2.val (fineLast 6 13479392))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.band2 := storeFineBlock 6 13479392 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 13495776)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 13495776)) edges3.val (fineLast 6 13495776))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.band3 := storeFineBlock 6 13495776 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages145Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P145 : AtomPage9 145 := finePage9 145 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P145 : GridPage atomGrid15 145 := finePage15 145 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages162Details
end SourceFineAtomPages162Details
open SourceFineAtomPages162Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 14560736)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14560736)) edges0.val (fineLast 6 14560736))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.band0 := storeFineBlock 6 14560736 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 14577120)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14577120)) edges1.val (fineLast 6 14577120))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.band1 := storeFineBlock 6 14577120 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 14593504)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14593504)) edges2.val (fineLast 6 14593504))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.band2 := storeFineBlock 6 14593504 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 14609888)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14609888)) edges3.val (fineLast 6 14609888))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.band3 := storeFineBlock 6 14609888 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages162Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P162 : AtomPage9 162 := finePage9 162 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P162 : GridPage atomGrid15 162 := finePage15 162 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages202Details
end SourceFineAtomPages202Details
open SourceFineAtomPages202Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 17182176)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17182176)) edges0.val (fineLast 6 17182176))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.band0 := storeFineBlock 6 17182176 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 17198560)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17198560)) edges1.val (fineLast 6 17198560))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.band1 := storeFineBlock 6 17198560 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 17214944)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17214944)) edges2.val (fineLast 6 17214944))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.band2 := storeFineBlock 6 17214944 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 17231328)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17231328)) edges3.val (fineLast 6 17231328))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.band3 := storeFineBlock 6 17231328 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages202Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P202 : AtomPage9 202 := finePage9 202 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P202 : GridPage atomGrid15 202 := finePage15 202 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages223Details
end SourceFineAtomPages223Details
open SourceFineAtomPages223Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 18558432)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18558432)) edges0.val (fineLast 6 18558432))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.band0 := storeFineBlock 6 18558432 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 18574816)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18574816)) edges1.val (fineLast 6 18574816))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.band1 := storeFineBlock 6 18574816 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 18591200)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18591200)) edges2.val (fineLast 6 18591200))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.band2 := storeFineBlock 6 18591200 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 18607584)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18607584)) edges3.val (fineLast 6 18607584))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.band3 := storeFineBlock 6 18607584 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages223Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P223 : AtomPage9 223 := finePage9 223 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P223 : GridPage atomGrid15 223 := finePage15 223 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages227Details
end SourceFineAtomPages227Details
open SourceFineAtomPages227Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 18820576)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18820576)) edges0.val (fineLast 6 18820576))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.band0 := storeFineBlock 6 18820576 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 18836960)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18836960)) edges1.val (fineLast 6 18836960))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.band1 := storeFineBlock 6 18836960 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 18853344)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18853344)) edges2.val (fineLast 6 18853344))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.band2 := storeFineBlock 6 18853344 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 18869728)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18869728)) edges3.val (fineLast 6 18869728))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.band3 := storeFineBlock 6 18869728 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages227Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P227 : AtomPage9 227 := finePage9 227 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P227 : GridPage atomGrid15 227 := finePage15 227 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages232Details
end SourceFineAtomPages232Details
open SourceFineAtomPages232Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.edges0 := savedNatural (fineEdgePacket micro1048576 5 19148256)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.flags0 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19148256)) edges0.val (fineLast 5 19148256))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.band0 := storeFineBlock 5 19148256 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.edges1 := savedNatural (fineEdgePacket micro1048576 5 19156448)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.flags1 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19156448)) edges1.val (fineLast 5 19156448))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.band1 := storeFineBlock 5 19156448 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.edges2 := savedNatural (fineEdgePacket micro1048576 5 19164640)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.flags2 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19164640)) edges2.val (fineLast 5 19164640))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.band2 := storeFineBlock 5 19164640 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.edges3 := savedNatural (fineEdgePacket micro1048576 5 19172832)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.flags3 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19172832)) edges3.val (fineLast 5 19172832))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.band3 := storeFineBlock 5 19172832 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.edges4 := savedNatural (fineEdgePacket micro1048576 5 19181024)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.flags4 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19181024)) edges4.val (fineLast 5 19181024))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.band4 := storeFineBlock 5 19181024 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.edges5 := savedNatural (fineEdgePacket micro1048576 5 19189216)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.flags5 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19189216)) edges5.val (fineLast 5 19189216))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.band5 := storeFineBlock 5 19189216 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.edges6 := savedNatural (fineEdgePacket micro1048576 5 19197408)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.flags6 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19197408)) edges6.val (fineLast 5 19197408))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.band6 := storeFineBlock 5 19197408 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.edges7 := savedNatural (fineEdgePacket micro1048576 5 19205600)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.flags7 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19205600)) edges7.val (fineLast 5 19205600))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.band7 := storeFineBlock 5 19205600 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages232Details.words15K7 := storedFineWords 15 band7

noncomputable def fineVerified9P232 : AtomPage9 232 := finePage9 232 (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7)))

noncomputable def fineVerified15P232 : GridPage atomGrid15 232 := finePage15 232 (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7)))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages240Details
end SourceFineAtomPages240Details
open SourceFineAtomPages240Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.edges0 := savedNatural (fineEdgePacket micro1048576 5 19672544)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.flags0 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19672544)) edges0.val (fineLast 5 19672544))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.band0 := storeFineBlock 5 19672544 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.edges1 := savedNatural (fineEdgePacket micro1048576 5 19680736)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.flags1 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19680736)) edges1.val (fineLast 5 19680736))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.band1 := storeFineBlock 5 19680736 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.edges2 := savedNatural (fineEdgePacket micro1048576 5 19688928)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.flags2 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19688928)) edges2.val (fineLast 5 19688928))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.band2 := storeFineBlock 5 19688928 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.edges3 := savedNatural (fineEdgePacket micro1048576 5 19697120)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.flags3 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19697120)) edges3.val (fineLast 5 19697120))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.band3 := storeFineBlock 5 19697120 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.edges4 := savedNatural (fineEdgePacket micro1048576 5 19705312)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.flags4 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19705312)) edges4.val (fineLast 5 19705312))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.band4 := storeFineBlock 5 19705312 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.edges5 := savedNatural (fineEdgePacket micro1048576 5 19713504)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.flags5 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19713504)) edges5.val (fineLast 5 19713504))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.band5 := storeFineBlock 5 19713504 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.edges6 := savedNatural (fineEdgePacket micro1048576 5 19721696)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.flags6 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19721696)) edges6.val (fineLast 5 19721696))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.band6 := storeFineBlock 5 19721696 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.edges7 := savedNatural (fineEdgePacket micro1048576 5 19729888)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.flags7 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19729888)) edges7.val (fineLast 5 19729888))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.band7 := storeFineBlock 5 19729888 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages240Details.words15K7 := storedFineWords 15 band7

noncomputable def fineVerified9P240 : AtomPage9 240 := finePage9 240 (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7)))

noncomputable def fineVerified15P240 : GridPage atomGrid15 240 := finePage15 240 (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7)))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages257Details
end SourceFineAtomPages257Details
open SourceFineAtomPages257Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges0 := savedNatural (fineEdgePacket micro1048576 4 20786656)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags0 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20786656)) edges0.val (fineLast 4 20786656))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band0 := storeFineBlock 4 20786656 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges1 := savedNatural (fineEdgePacket micro1048576 4 20790752)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags1 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20790752)) edges1.val (fineLast 4 20790752))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band1 := storeFineBlock 4 20790752 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges2 := savedNatural (fineEdgePacket micro1048576 4 20794848)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags2 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20794848)) edges2.val (fineLast 4 20794848))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band2 := storeFineBlock 4 20794848 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges3 := savedNatural (fineEdgePacket micro1048576 4 20798944)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags3 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20798944)) edges3.val (fineLast 4 20798944))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band3 := storeFineBlock 4 20798944 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges4 := savedNatural (fineEdgePacket micro1048576 4 20803040)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags4 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20803040)) edges4.val (fineLast 4 20803040))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band4 := storeFineBlock 4 20803040 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges5 := savedNatural (fineEdgePacket micro1048576 4 20807136)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags5 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20807136)) edges5.val (fineLast 4 20807136))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band5 := storeFineBlock 4 20807136 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges6 := savedNatural (fineEdgePacket micro1048576 4 20811232)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags6 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20811232)) edges6.val (fineLast 4 20811232))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band6 := storeFineBlock 4 20811232 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges7 := savedNatural (fineEdgePacket micro1048576 4 20815328)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags7 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20815328)) edges7.val (fineLast 4 20815328))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band7 := storeFineBlock 4 20815328 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K7 := storedFineWords 15 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges8 := savedNatural (fineEdgePacket micro1048576 4 20819424)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags8 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20819424)) edges8.val (fineLast 4 20819424))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band8 := storeFineBlock 4 20819424 edges8 flags8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K8 := storedFineWords 9 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K8 := storedFineWords 15 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges9 := savedNatural (fineEdgePacket micro1048576 4 20823520)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags9 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20823520)) edges9.val (fineLast 4 20823520))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band9 := storeFineBlock 4 20823520 edges9 flags9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K9 := storedFineWords 9 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K9 := storedFineWords 15 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges10 := savedNatural (fineEdgePacket micro1048576 4 20827616)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags10 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20827616)) edges10.val (fineLast 4 20827616))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band10 := storeFineBlock 4 20827616 edges10 flags10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K10 := storedFineWords 9 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K10 := storedFineWords 15 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges11 := savedNatural (fineEdgePacket micro1048576 4 20831712)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags11 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20831712)) edges11.val (fineLast 4 20831712))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band11 := storeFineBlock 4 20831712 edges11 flags11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K11 := storedFineWords 9 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K11 := storedFineWords 15 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges12 := savedNatural (fineEdgePacket micro1048576 4 20835808)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags12 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20835808)) edges12.val (fineLast 4 20835808))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band12 := storeFineBlock 4 20835808 edges12 flags12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K12 := storedFineWords 9 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K12 := storedFineWords 15 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges13 := savedNatural (fineEdgePacket micro1048576 4 20839904)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags13 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20839904)) edges13.val (fineLast 4 20839904))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band13 := storeFineBlock 4 20839904 edges13 flags13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K13 := storedFineWords 9 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K13 := storedFineWords 15 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges14 := savedNatural (fineEdgePacket micro1048576 4 20844000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags14 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20844000)) edges14.val (fineLast 4 20844000))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band14 := storeFineBlock 4 20844000 edges14 flags14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K14 := storedFineWords 9 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K14 := storedFineWords 15 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.edges15 := savedNatural (fineEdgePacket micro1048576 4 20848096)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.flags15 :=
  savedNatural (flagWord (8+4) (fineWidth (fineLast 4 20848096)) edges15.val (fineLast 4 20848096))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.band15 := storeFineBlock 4 20848096 edges15 flags15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words9K15 := storedFineWords 9 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages257Details.words15K15 := storedFineWords 15 band15

noncomputable def fineVerified9P257 : AtomPage9 257 := finePage9 257 (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15))))

noncomputable def fineVerified15P257 : GridPage atomGrid15 257 := finePage15 257 (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages267Details
end SourceFineAtomPages267Details
open SourceFineAtomPages267Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges0 := savedNatural (fineEdgePacket micro1048576 3 21442016)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags0 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21442016)) edges0.val (fineLast 3 21442016))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band0 := storeFineBlock 3 21442016 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges1 := savedNatural (fineEdgePacket micro1048576 3 21444064)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags1 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21444064)) edges1.val (fineLast 3 21444064))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band1 := storeFineBlock 3 21444064 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges2 := savedNatural (fineEdgePacket micro1048576 3 21446112)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags2 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21446112)) edges2.val (fineLast 3 21446112))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band2 := storeFineBlock 3 21446112 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges3 := savedNatural (fineEdgePacket micro1048576 3 21448160)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags3 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21448160)) edges3.val (fineLast 3 21448160))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band3 := storeFineBlock 3 21448160 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges4 := savedNatural (fineEdgePacket micro1048576 3 21450208)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags4 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21450208)) edges4.val (fineLast 3 21450208))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band4 := storeFineBlock 3 21450208 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges5 := savedNatural (fineEdgePacket micro1048576 3 21452256)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags5 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21452256)) edges5.val (fineLast 3 21452256))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band5 := storeFineBlock 3 21452256 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges6 := savedNatural (fineEdgePacket micro1048576 3 21454304)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags6 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21454304)) edges6.val (fineLast 3 21454304))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band6 := storeFineBlock 3 21454304 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges7 := savedNatural (fineEdgePacket micro1048576 3 21456352)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags7 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21456352)) edges7.val (fineLast 3 21456352))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band7 := storeFineBlock 3 21456352 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K7 := storedFineWords 15 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges8 := savedNatural (fineEdgePacket micro1048576 3 21458400)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags8 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21458400)) edges8.val (fineLast 3 21458400))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band8 := storeFineBlock 3 21458400 edges8 flags8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K8 := storedFineWords 9 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K8 := storedFineWords 15 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges9 := savedNatural (fineEdgePacket micro1048576 3 21460448)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags9 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21460448)) edges9.val (fineLast 3 21460448))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band9 := storeFineBlock 3 21460448 edges9 flags9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K9 := storedFineWords 9 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K9 := storedFineWords 15 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges10 := savedNatural (fineEdgePacket micro1048576 3 21462496)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags10 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21462496)) edges10.val (fineLast 3 21462496))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band10 := storeFineBlock 3 21462496 edges10 flags10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K10 := storedFineWords 9 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K10 := storedFineWords 15 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges11 := savedNatural (fineEdgePacket micro1048576 3 21464544)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags11 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21464544)) edges11.val (fineLast 3 21464544))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band11 := storeFineBlock 3 21464544 edges11 flags11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K11 := storedFineWords 9 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K11 := storedFineWords 15 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges12 := savedNatural (fineEdgePacket micro1048576 3 21466592)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags12 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21466592)) edges12.val (fineLast 3 21466592))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band12 := storeFineBlock 3 21466592 edges12 flags12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K12 := storedFineWords 9 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K12 := storedFineWords 15 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges13 := savedNatural (fineEdgePacket micro1048576 3 21468640)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags13 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21468640)) edges13.val (fineLast 3 21468640))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band13 := storeFineBlock 3 21468640 edges13 flags13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K13 := storedFineWords 9 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K13 := storedFineWords 15 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges14 := savedNatural (fineEdgePacket micro1048576 3 21470688)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags14 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21470688)) edges14.val (fineLast 3 21470688))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band14 := storeFineBlock 3 21470688 edges14 flags14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K14 := storedFineWords 9 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K14 := storedFineWords 15 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges15 := savedNatural (fineEdgePacket micro1048576 3 21472736)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags15 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21472736)) edges15.val (fineLast 3 21472736))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band15 := storeFineBlock 3 21472736 edges15 flags15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K15 := storedFineWords 9 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K15 := storedFineWords 15 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges16 := savedNatural (fineEdgePacket micro1048576 3 21474784)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags16 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21474784)) edges16.val (fineLast 3 21474784))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band16 := storeFineBlock 3 21474784 edges16 flags16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K16 := storedFineWords 9 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K16 := storedFineWords 15 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges17 := savedNatural (fineEdgePacket micro1048576 3 21476832)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags17 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21476832)) edges17.val (fineLast 3 21476832))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band17 := storeFineBlock 3 21476832 edges17 flags17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K17 := storedFineWords 9 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K17 := storedFineWords 15 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges18 := savedNatural (fineEdgePacket micro1048576 3 21478880)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags18 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21478880)) edges18.val (fineLast 3 21478880))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band18 := storeFineBlock 3 21478880 edges18 flags18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K18 := storedFineWords 9 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K18 := storedFineWords 15 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges19 := savedNatural (fineEdgePacket micro1048576 3 21480928)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags19 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21480928)) edges19.val (fineLast 3 21480928))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band19 := storeFineBlock 3 21480928 edges19 flags19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K19 := storedFineWords 9 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K19 := storedFineWords 15 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges20 := savedNatural (fineEdgePacket micro1048576 3 21482976)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags20 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21482976)) edges20.val (fineLast 3 21482976))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band20 := storeFineBlock 3 21482976 edges20 flags20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K20 := storedFineWords 9 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K20 := storedFineWords 15 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges21 := savedNatural (fineEdgePacket micro1048576 3 21485024)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags21 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21485024)) edges21.val (fineLast 3 21485024))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band21 := storeFineBlock 3 21485024 edges21 flags21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K21 := storedFineWords 9 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K21 := storedFineWords 15 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges22 := savedNatural (fineEdgePacket micro1048576 3 21487072)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags22 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21487072)) edges22.val (fineLast 3 21487072))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band22 := storeFineBlock 3 21487072 edges22 flags22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K22 := storedFineWords 9 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K22 := storedFineWords 15 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges23 := savedNatural (fineEdgePacket micro1048576 3 21489120)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags23 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21489120)) edges23.val (fineLast 3 21489120))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band23 := storeFineBlock 3 21489120 edges23 flags23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K23 := storedFineWords 9 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K23 := storedFineWords 15 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges24 := savedNatural (fineEdgePacket micro1048576 3 21491168)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags24 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21491168)) edges24.val (fineLast 3 21491168))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band24 := storeFineBlock 3 21491168 edges24 flags24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K24 := storedFineWords 9 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K24 := storedFineWords 15 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges25 := savedNatural (fineEdgePacket micro1048576 3 21493216)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags25 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21493216)) edges25.val (fineLast 3 21493216))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band25 := storeFineBlock 3 21493216 edges25 flags25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K25 := storedFineWords 9 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K25 := storedFineWords 15 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges26 := savedNatural (fineEdgePacket micro1048576 3 21495264)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags26 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21495264)) edges26.val (fineLast 3 21495264))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band26 := storeFineBlock 3 21495264 edges26 flags26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K26 := storedFineWords 9 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K26 := storedFineWords 15 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges27 := savedNatural (fineEdgePacket micro1048576 3 21497312)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags27 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21497312)) edges27.val (fineLast 3 21497312))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band27 := storeFineBlock 3 21497312 edges27 flags27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K27 := storedFineWords 9 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K27 := storedFineWords 15 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges28 := savedNatural (fineEdgePacket micro1048576 3 21499360)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags28 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21499360)) edges28.val (fineLast 3 21499360))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band28 := storeFineBlock 3 21499360 edges28 flags28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K28 := storedFineWords 9 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K28 := storedFineWords 15 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges29 := savedNatural (fineEdgePacket micro1048576 3 21501408)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags29 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21501408)) edges29.val (fineLast 3 21501408))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band29 := storeFineBlock 3 21501408 edges29 flags29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K29 := storedFineWords 9 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K29 := storedFineWords 15 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges30 := savedNatural (fineEdgePacket micro1048576 3 21503456)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags30 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21503456)) edges30.val (fineLast 3 21503456))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band30 := storeFineBlock 3 21503456 edges30 flags30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K30 := storedFineWords 9 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K30 := storedFineWords 15 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.edges31 := savedNatural (fineEdgePacket micro1048576 3 21505504)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.flags31 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21505504)) edges31.val (fineLast 3 21505504))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.band31 := storeFineBlock 3 21505504 edges31 flags31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words9K31 := storedFineWords 9 band31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages267Details.words15K31 := storedFineWords 15 band31

noncomputable def fineVerified9P267 : AtomPage9 267 := finePage9 267 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K16 words9K17) (joinFineWords words9K18 words9K19)) (joinFineWords (joinFineWords words9K20 words9K21) (joinFineWords words9K22 words9K23))) (joinFineWords (joinFineWords (joinFineWords words9K24 words9K25) (joinFineWords words9K26 words9K27)) (joinFineWords (joinFineWords words9K28 words9K29) (joinFineWords words9K30 words9K31)))))

noncomputable def fineVerified15P267 : GridPage atomGrid15 267 := finePage15 267 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K16 words15K17) (joinFineWords words15K18 words15K19)) (joinFineWords (joinFineWords words15K20 words15K21) (joinFineWords words15K22 words15K23))) (joinFineWords (joinFineWords (joinFineWords words15K24 words15K25) (joinFineWords words15K26 words15K27)) (joinFineWords (joinFineWords words15K28 words15K29) (joinFineWords words15K30 words15K31)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages30Details
end SourceFineAtomPages30Details
open SourceFineAtomPages30Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 5909984)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5909984)) edges0.val (fineLast 6 5909984))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.band0 := storeFineBlock 6 5909984 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 5926368)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5926368)) edges1.val (fineLast 6 5926368))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.band1 := storeFineBlock 6 5926368 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 5942752)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5942752)) edges2.val (fineLast 6 5942752))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.band2 := storeFineBlock 6 5942752 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 5959136)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5959136)) edges3.val (fineLast 6 5959136))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.band3 := storeFineBlock 6 5959136 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages30Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P30 : AtomPage9 30 := finePage9 30 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P30 : GridPage atomGrid15 30 := finePage15 30 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages69Details
end SourceFineAtomPages69Details
open SourceFineAtomPages69Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 8465888)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8465888)) edges0.val (fineLast 6 8465888))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.band0 := storeFineBlock 6 8465888 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 8482272)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8482272)) edges1.val (fineLast 6 8482272))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.band1 := storeFineBlock 6 8482272 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 8498656)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8498656)) edges2.val (fineLast 6 8498656))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.band2 := storeFineBlock 6 8498656 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 8515040)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8515040)) edges3.val (fineLast 6 8515040))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.band3 := storeFineBlock 6 8515040 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages69Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P69 : AtomPage9 69 := finePage9 69 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P69 : GridPage atomGrid15 69 := finePage15 69 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages70Details
end SourceFineAtomPages70Details
open SourceFineAtomPages70Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 8531424)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8531424)) edges0.val (fineLast 6 8531424))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.band0 := storeFineBlock 6 8531424 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 8547808)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8547808)) edges1.val (fineLast 6 8547808))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.band1 := storeFineBlock 6 8547808 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 8564192)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8564192)) edges2.val (fineLast 6 8564192))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.band2 := storeFineBlock 6 8564192 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 8580576)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8580576)) edges3.val (fineLast 6 8580576))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.band3 := storeFineBlock 6 8580576 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages70Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P70 : AtomPage9 70 := finePage9 70 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P70 : GridPage atomGrid15 70 := finePage15 70 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem profile277134 : Bounds 277134 69120 1233888 1303008 :=
  test_sound (ps:=[2, 3, 11, 13, 17, 19]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

def prefixStage277134 : CountStage 2 277134 := by
  let first : CountStage 2 2 := ⟨rank0 2,initial (by decide)⟩
  let at3 := first.sift 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at11 := at3.sift 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at13 := at11.sift 13 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at17 := at13.sift 17 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at19 := at17.sift 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact at19

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

abbrev density21 : ℚ := 44144787456000/(304250263527210*12)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P160D4Details
end SourceFineClass9C1P160D4Details
open SourceFineClass9C1P160D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P160D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 160 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P160 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P161 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P162 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P163 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P164 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P165 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P166 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P167 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P168 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P169 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P170 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P171 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P172 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P173 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P174 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P175 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P160D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 160 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P160D4Details
end SourceFineClass9C3P160D4Details
open SourceFineClass9C3P160D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P160D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 160 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P160 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P161 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P162 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P163 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P164 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P165 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P166 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P167 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P168 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P169 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P170 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P171 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P172 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P173 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P174 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P175 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P160D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 160 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

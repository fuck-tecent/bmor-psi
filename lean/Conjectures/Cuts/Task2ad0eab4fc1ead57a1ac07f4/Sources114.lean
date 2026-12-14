import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources119
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources122
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources15
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.MomentWords

theorem wideMoment_append {w n d len : ℕ} (hw : 24 ≤ w) (up : w ≤ 26)
    (room : n+d ≤ len) (cap : n+d ≤ 2^25) (offset : ℕ) (f : ℕ → ℕ) (fit : Fits w len f) :
    wideMoment w (n+d) offset (packed w len f) =
      wideMoment w n offset (packed w len f) +
      wideMoment w d (offset+n) (cut w d n (packed w len f)) := by
  rw [wideMoment_eq hw up room cap offset f fit,
    wideMoment_eq hw up (show n ≤ len by omega) (show n ≤ 2^25 by omega) offset f fit,
    cut_eq f fit room,
    wideMoment_eq hw up le_rfl (show d ≤ 2^25 by omega) (offset+n) (fun i => f (n+i))
      (fun i hi => fit _ (by omega))]
  unfold moment
  rw [sum_range_add]
  simp only [Nat.add_assoc]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P0S0G8 : TargetPiece 96 (edgeSequence bandLayout1048576 0 0) 131072 16384 :=
  (compactConsecutiveSlice bandLayout1048576 0 0 131072 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1653
    | 1 => savedPage _ _ _ fourValue1048576D12J1654
    | 2 => savedPage _ _ _ fourValue1048576D12J1655
    | 3 => savedPage _ _ _ fourValue1048576D12J1656
    | 4 => savedPage _ _ _ fourValue1048576D12J1657
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P1S0G4 : TargetPiece 96 (edgeSequence bandLayout1048576 1 0) 65536 16384 :=
  (compactConsecutiveSlice bandLayout1048576 1 0 65536 16384 12 3 (by decide) (by decide) (fun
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
noncomputable def edgeGroup1048576P1S2G2 : TargetPiece 96 (edgeSequence bandLayout1048576 1 2) 32768 16384 :=
  (compactConsecutiveSlice bandLayout1048576 1 2 32768 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1693
    | 1 => savedPage _ _ _ fourValue1048576D12J1694
    | 2 => savedPage _ _ _ fourValue1048576D12J1695
    | 3 => savedPage _ _ _ fourValue1048576D12J1696
    | 4 => savedPage _ _ _ fourValue1048576D12J1697
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P1S2G9 : TargetPiece 96 (edgeSequence bandLayout1048576 1 2) 147456 16384 :=
  (compactConsecutiveSlice bandLayout1048576 1 2 147456 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1721
    | 1 => savedPage _ _ _ fourValue1048576D12J1722
    | 2 => savedPage _ _ _ fourValue1048576D12J1723
    | 3 => savedPage _ _ _ fourValue1048576D12J1724
    | 4 => savedPage _ _ _ fourValue1048576D12J1725
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P2S0G10 : TargetPiece 96 (edgeSequence bandLayout1048576 2 0) 163840 16384 :=
  (compactConsecutiveSlice bandLayout1048576 2 0 163840 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1661
    | 1 => savedPage _ _ _ fourValue1048576D12J1662
    | 2 => savedPage _ _ _ fourValue1048576D12J1663
    | 3 => savedPage _ _ _ fourValue1048576D12J1664
    | 4 => savedPage _ _ _ fourValue1048576D12J1665
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P3S2G19 : TargetPiece 96 (edgeSequence bandLayout1048576 3 2) 311296 16384 :=
  (compactConsecutiveSlice bandLayout1048576 3 2 311296 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1761
    | 1 => savedPage _ _ _ fourValue1048576D12J1762
    | 2 => savedPage _ _ _ fourValue1048576D12J1763
    | 3 => savedPage _ _ _ fourValue1048576D12J1764
    | 4 => savedPage _ _ _ fourValue1048576D12J1765
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P3S2G20 : TargetPiece 96 (edgeSequence bandLayout1048576 3 2) 327680 13785 :=
  (compactConsecutiveSlice bandLayout1048576 3 2 327680 13785 12 2 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1765
    | 1 => savedPage _ _ _ fourValue1048576D12J1766
    | 2 => savedPage _ _ _ fourValue1048576D12J1767
    | 3 => savedPage _ _ _ fourValue1048576D12J1768
    | a+4 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages109Details
end SourceFineAtomPages109Details
open SourceFineAtomPages109Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 11087328)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11087328)) edges0.val (fineLast 6 11087328))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.band0 := storeFineBlock 6 11087328 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 11103712)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11103712)) edges1.val (fineLast 6 11103712))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.band1 := storeFineBlock 6 11103712 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 11120096)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11120096)) edges2.val (fineLast 6 11120096))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.band2 := storeFineBlock 6 11120096 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 11136480)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11136480)) edges3.val (fineLast 6 11136480))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.band3 := storeFineBlock 6 11136480 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages109Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P109 : AtomPage9 109 := finePage9 109 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P109 : GridPage atomGrid15 109 := finePage15 109 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages118Details
end SourceFineAtomPages118Details
open SourceFineAtomPages118Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 11677152)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11677152)) edges0.val (fineLast 6 11677152))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.band0 := storeFineBlock 6 11677152 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 11693536)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11693536)) edges1.val (fineLast 6 11693536))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.band1 := storeFineBlock 6 11693536 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 11709920)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11709920)) edges2.val (fineLast 6 11709920))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.band2 := storeFineBlock 6 11709920 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 11726304)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11726304)) edges3.val (fineLast 6 11726304))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.band3 := storeFineBlock 6 11726304 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages118Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P118 : AtomPage9 118 := finePage9 118 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P118 : GridPage atomGrid15 118 := finePage15 118 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages125Details
end SourceFineAtomPages125Details
open SourceFineAtomPages125Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 12135904)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12135904)) edges0.val (fineLast 6 12135904))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.band0 := storeFineBlock 6 12135904 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 12152288)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12152288)) edges1.val (fineLast 6 12152288))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.band1 := storeFineBlock 6 12152288 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 12168672)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12168672)) edges2.val (fineLast 6 12168672))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.band2 := storeFineBlock 6 12168672 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 12185056)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12185056)) edges3.val (fineLast 6 12185056))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.band3 := storeFineBlock 6 12185056 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages125Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P125 : AtomPage9 125 := finePage9 125 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P125 : GridPage atomGrid15 125 := finePage15 125 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages160Details
end SourceFineAtomPages160Details
open SourceFineAtomPages160Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 14429664)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14429664)) edges0.val (fineLast 6 14429664))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.band0 := storeFineBlock 6 14429664 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 14446048)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14446048)) edges1.val (fineLast 6 14446048))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.band1 := storeFineBlock 6 14446048 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 14462432)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14462432)) edges2.val (fineLast 6 14462432))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.band2 := storeFineBlock 6 14462432 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 14478816)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 14478816)) edges3.val (fineLast 6 14478816))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.band3 := storeFineBlock 6 14478816 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages160Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P160 : AtomPage9 160 := finePage9 160 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P160 : GridPage atomGrid15 160 := finePage15 160 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages177Details
end SourceFineAtomPages177Details
open SourceFineAtomPages177Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 15543776)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15543776)) edges0.val (fineLast 6 15543776))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.band0 := storeFineBlock 6 15543776 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 15560160)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15560160)) edges1.val (fineLast 6 15560160))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.band1 := storeFineBlock 6 15560160 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 15576544)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15576544)) edges2.val (fineLast 6 15576544))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.band2 := storeFineBlock 6 15576544 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 15592928)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15592928)) edges3.val (fineLast 6 15592928))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.band3 := storeFineBlock 6 15592928 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages177Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P177 : AtomPage9 177 := finePage9 177 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P177 : GridPage atomGrid15 177 := finePage15 177 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages188Details
end SourceFineAtomPages188Details
open SourceFineAtomPages188Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 16264672)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16264672)) edges0.val (fineLast 6 16264672))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.band0 := storeFineBlock 6 16264672 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 16281056)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16281056)) edges1.val (fineLast 6 16281056))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.band1 := storeFineBlock 6 16281056 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 16297440)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16297440)) edges2.val (fineLast 6 16297440))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.band2 := storeFineBlock 6 16297440 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 16313824)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16313824)) edges3.val (fineLast 6 16313824))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.band3 := storeFineBlock 6 16313824 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages188Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P188 : AtomPage9 188 := finePage9 188 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P188 : GridPage atomGrid15 188 := finePage15 188 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages196Details
end SourceFineAtomPages196Details
open SourceFineAtomPages196Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 16788960)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16788960)) edges0.val (fineLast 6 16788960))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.band0 := storeFineBlock 6 16788960 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 16805344)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16805344)) edges1.val (fineLast 6 16805344))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.band1 := storeFineBlock 6 16805344 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 16821728)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16821728)) edges2.val (fineLast 6 16821728))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.band2 := storeFineBlock 6 16821728 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 16838112)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16838112)) edges3.val (fineLast 6 16838112))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.band3 := storeFineBlock 6 16838112 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages196Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P196 : AtomPage9 196 := finePage9 196 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P196 : GridPage atomGrid15 196 := finePage15 196 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages200Details
end SourceFineAtomPages200Details
open SourceFineAtomPages200Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 17051104)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17051104)) edges0.val (fineLast 6 17051104))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.band0 := storeFineBlock 6 17051104 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 17067488)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17067488)) edges1.val (fineLast 6 17067488))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.band1 := storeFineBlock 6 17067488 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 17083872)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17083872)) edges2.val (fineLast 6 17083872))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.band2 := storeFineBlock 6 17083872 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 17100256)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17100256)) edges3.val (fineLast 6 17100256))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.band3 := storeFineBlock 6 17100256 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages200Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P200 : AtomPage9 200 := finePage9 200 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P200 : GridPage atomGrid15 200 := finePage15 200 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages211Details
end SourceFineAtomPages211Details
open SourceFineAtomPages211Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 17772000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17772000)) edges0.val (fineLast 6 17772000))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.band0 := storeFineBlock 6 17772000 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 17788384)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17788384)) edges1.val (fineLast 6 17788384))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.band1 := storeFineBlock 6 17788384 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 17804768)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17804768)) edges2.val (fineLast 6 17804768))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.band2 := storeFineBlock 6 17804768 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 17821152)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 17821152)) edges3.val (fineLast 6 17821152))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.band3 := storeFineBlock 6 17821152 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages211Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P211 : AtomPage9 211 := finePage9 211 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P211 : GridPage atomGrid15 211 := finePage15 211 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages238Details
end SourceFineAtomPages238Details
open SourceFineAtomPages238Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.edges0 := savedNatural (fineEdgePacket micro1048576 5 19541472)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.flags0 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19541472)) edges0.val (fineLast 5 19541472))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.band0 := storeFineBlock 5 19541472 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.edges1 := savedNatural (fineEdgePacket micro1048576 5 19549664)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.flags1 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19549664)) edges1.val (fineLast 5 19549664))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.band1 := storeFineBlock 5 19549664 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.edges2 := savedNatural (fineEdgePacket micro1048576 5 19557856)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.flags2 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19557856)) edges2.val (fineLast 5 19557856))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.band2 := storeFineBlock 5 19557856 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.edges3 := savedNatural (fineEdgePacket micro1048576 5 19566048)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.flags3 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19566048)) edges3.val (fineLast 5 19566048))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.band3 := storeFineBlock 5 19566048 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.edges4 := savedNatural (fineEdgePacket micro1048576 5 19574240)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.flags4 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19574240)) edges4.val (fineLast 5 19574240))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.band4 := storeFineBlock 5 19574240 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.edges5 := savedNatural (fineEdgePacket micro1048576 5 19582432)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.flags5 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19582432)) edges5.val (fineLast 5 19582432))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.band5 := storeFineBlock 5 19582432 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.edges6 := savedNatural (fineEdgePacket micro1048576 5 19590624)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.flags6 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19590624)) edges6.val (fineLast 5 19590624))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.band6 := storeFineBlock 5 19590624 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.edges7 := savedNatural (fineEdgePacket micro1048576 5 19598816)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.flags7 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 19598816)) edges7.val (fineLast 5 19598816))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.band7 := storeFineBlock 5 19598816 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages238Details.words15K7 := storedFineWords 15 band7

noncomputable def fineVerified9P238 : AtomPage9 238 := finePage9 238 (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7)))

noncomputable def fineVerified15P238 : GridPage atomGrid15 238 := finePage15 238 (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7)))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages245Details
end SourceFineAtomPages245Details
open SourceFineAtomPages245Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.edges0 := savedNatural (fineEdgePacket micro1048576 5 20000224)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.flags0 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20000224)) edges0.val (fineLast 5 20000224))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.band0 := storeFineBlock 5 20000224 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.edges1 := savedNatural (fineEdgePacket micro1048576 5 20008416)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.flags1 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20008416)) edges1.val (fineLast 5 20008416))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.band1 := storeFineBlock 5 20008416 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.edges2 := savedNatural (fineEdgePacket micro1048576 5 20016608)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.flags2 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20016608)) edges2.val (fineLast 5 20016608))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.band2 := storeFineBlock 5 20016608 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.edges3 := savedNatural (fineEdgePacket micro1048576 5 20024800)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.flags3 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20024800)) edges3.val (fineLast 5 20024800))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.band3 := storeFineBlock 5 20024800 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.edges4 := savedNatural (fineEdgePacket micro1048576 5 20032992)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.flags4 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20032992)) edges4.val (fineLast 5 20032992))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.band4 := storeFineBlock 5 20032992 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.edges5 := savedNatural (fineEdgePacket micro1048576 5 20041184)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.flags5 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20041184)) edges5.val (fineLast 5 20041184))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.band5 := storeFineBlock 5 20041184 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.edges6 := savedNatural (fineEdgePacket micro1048576 5 20049376)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.flags6 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20049376)) edges6.val (fineLast 5 20049376))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.band6 := storeFineBlock 5 20049376 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.edges7 := savedNatural (fineEdgePacket micro1048576 5 20057568)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.flags7 :=
  savedNatural (flagWord (8+5) (fineWidth (fineLast 5 20057568)) edges7.val (fineLast 5 20057568))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.band7 := storeFineBlock 5 20057568 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages245Details.words15K7 := storedFineWords 15 band7

noncomputable def fineVerified9P245 : AtomPage9 245 := finePage9 245 (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7)))

noncomputable def fineVerified15P245 : GridPage atomGrid15 245 := finePage15 245 (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7)))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages25Details
end SourceFineAtomPages25Details
open SourceFineAtomPages25Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 5582304)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5582304)) edges0.val (fineLast 6 5582304))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.band0 := storeFineBlock 6 5582304 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 5598688)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5598688)) edges1.val (fineLast 6 5598688))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.band1 := storeFineBlock 6 5598688 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 5615072)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5615072)) edges2.val (fineLast 6 5615072))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.band2 := storeFineBlock 6 5615072 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 5631456)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 5631456)) edges3.val (fineLast 6 5631456))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.band3 := storeFineBlock 6 5631456 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages25Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P25 : AtomPage9 25 := finePage9 25 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P25 : GridPage atomGrid15 25 := finePage15 25 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages268Details
end SourceFineAtomPages268Details
open SourceFineAtomPages268Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges0 := savedNatural (fineEdgePacket micro1048576 3 21507552)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags0 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21507552)) edges0.val (fineLast 3 21507552))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band0 := storeFineBlock 3 21507552 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges1 := savedNatural (fineEdgePacket micro1048576 3 21509600)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags1 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21509600)) edges1.val (fineLast 3 21509600))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band1 := storeFineBlock 3 21509600 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges2 := savedNatural (fineEdgePacket micro1048576 3 21511648)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags2 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21511648)) edges2.val (fineLast 3 21511648))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band2 := storeFineBlock 3 21511648 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges3 := savedNatural (fineEdgePacket micro1048576 3 21513696)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags3 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21513696)) edges3.val (fineLast 3 21513696))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band3 := storeFineBlock 3 21513696 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges4 := savedNatural (fineEdgePacket micro1048576 3 21515744)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags4 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21515744)) edges4.val (fineLast 3 21515744))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band4 := storeFineBlock 3 21515744 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges5 := savedNatural (fineEdgePacket micro1048576 3 21517792)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags5 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21517792)) edges5.val (fineLast 3 21517792))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band5 := storeFineBlock 3 21517792 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges6 := savedNatural (fineEdgePacket micro1048576 3 21519840)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags6 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21519840)) edges6.val (fineLast 3 21519840))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band6 := storeFineBlock 3 21519840 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges7 := savedNatural (fineEdgePacket micro1048576 3 21521888)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags7 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21521888)) edges7.val (fineLast 3 21521888))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band7 := storeFineBlock 3 21521888 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K7 := storedFineWords 15 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges8 := savedNatural (fineEdgePacket micro1048576 3 21523936)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags8 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21523936)) edges8.val (fineLast 3 21523936))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band8 := storeFineBlock 3 21523936 edges8 flags8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K8 := storedFineWords 9 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K8 := storedFineWords 15 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges9 := savedNatural (fineEdgePacket micro1048576 3 21525984)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags9 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21525984)) edges9.val (fineLast 3 21525984))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band9 := storeFineBlock 3 21525984 edges9 flags9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K9 := storedFineWords 9 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K9 := storedFineWords 15 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges10 := savedNatural (fineEdgePacket micro1048576 3 21528032)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags10 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21528032)) edges10.val (fineLast 3 21528032))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band10 := storeFineBlock 3 21528032 edges10 flags10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K10 := storedFineWords 9 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K10 := storedFineWords 15 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges11 := savedNatural (fineEdgePacket micro1048576 3 21530080)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags11 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21530080)) edges11.val (fineLast 3 21530080))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band11 := storeFineBlock 3 21530080 edges11 flags11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K11 := storedFineWords 9 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K11 := storedFineWords 15 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges12 := savedNatural (fineEdgePacket micro1048576 3 21532128)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags12 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21532128)) edges12.val (fineLast 3 21532128))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band12 := storeFineBlock 3 21532128 edges12 flags12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K12 := storedFineWords 9 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K12 := storedFineWords 15 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges13 := savedNatural (fineEdgePacket micro1048576 3 21534176)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags13 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21534176)) edges13.val (fineLast 3 21534176))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band13 := storeFineBlock 3 21534176 edges13 flags13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K13 := storedFineWords 9 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K13 := storedFineWords 15 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges14 := savedNatural (fineEdgePacket micro1048576 3 21536224)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags14 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21536224)) edges14.val (fineLast 3 21536224))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band14 := storeFineBlock 3 21536224 edges14 flags14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K14 := storedFineWords 9 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K14 := storedFineWords 15 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges15 := savedNatural (fineEdgePacket micro1048576 3 21538272)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags15 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21538272)) edges15.val (fineLast 3 21538272))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band15 := storeFineBlock 3 21538272 edges15 flags15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K15 := storedFineWords 9 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K15 := storedFineWords 15 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges16 := savedNatural (fineEdgePacket micro1048576 3 21540320)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags16 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21540320)) edges16.val (fineLast 3 21540320))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band16 := storeFineBlock 3 21540320 edges16 flags16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K16 := storedFineWords 9 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K16 := storedFineWords 15 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges17 := savedNatural (fineEdgePacket micro1048576 3 21542368)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags17 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21542368)) edges17.val (fineLast 3 21542368))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band17 := storeFineBlock 3 21542368 edges17 flags17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K17 := storedFineWords 9 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K17 := storedFineWords 15 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges18 := savedNatural (fineEdgePacket micro1048576 3 21544416)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags18 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21544416)) edges18.val (fineLast 3 21544416))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band18 := storeFineBlock 3 21544416 edges18 flags18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K18 := storedFineWords 9 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K18 := storedFineWords 15 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges19 := savedNatural (fineEdgePacket micro1048576 3 21546464)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags19 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21546464)) edges19.val (fineLast 3 21546464))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band19 := storeFineBlock 3 21546464 edges19 flags19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K19 := storedFineWords 9 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K19 := storedFineWords 15 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges20 := savedNatural (fineEdgePacket micro1048576 3 21548512)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags20 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21548512)) edges20.val (fineLast 3 21548512))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band20 := storeFineBlock 3 21548512 edges20 flags20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K20 := storedFineWords 9 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K20 := storedFineWords 15 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges21 := savedNatural (fineEdgePacket micro1048576 3 21550560)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags21 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21550560)) edges21.val (fineLast 3 21550560))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band21 := storeFineBlock 3 21550560 edges21 flags21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K21 := storedFineWords 9 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K21 := storedFineWords 15 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges22 := savedNatural (fineEdgePacket micro1048576 3 21552608)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags22 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21552608)) edges22.val (fineLast 3 21552608))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band22 := storeFineBlock 3 21552608 edges22 flags22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K22 := storedFineWords 9 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K22 := storedFineWords 15 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges23 := savedNatural (fineEdgePacket micro1048576 3 21554656)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags23 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21554656)) edges23.val (fineLast 3 21554656))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band23 := storeFineBlock 3 21554656 edges23 flags23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K23 := storedFineWords 9 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K23 := storedFineWords 15 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges24 := savedNatural (fineEdgePacket micro1048576 3 21556704)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags24 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21556704)) edges24.val (fineLast 3 21556704))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band24 := storeFineBlock 3 21556704 edges24 flags24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K24 := storedFineWords 9 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K24 := storedFineWords 15 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges25 := savedNatural (fineEdgePacket micro1048576 3 21558752)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags25 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21558752)) edges25.val (fineLast 3 21558752))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band25 := storeFineBlock 3 21558752 edges25 flags25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K25 := storedFineWords 9 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K25 := storedFineWords 15 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges26 := savedNatural (fineEdgePacket micro1048576 3 21560800)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags26 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21560800)) edges26.val (fineLast 3 21560800))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band26 := storeFineBlock 3 21560800 edges26 flags26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K26 := storedFineWords 9 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K26 := storedFineWords 15 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges27 := savedNatural (fineEdgePacket micro1048576 3 21562848)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags27 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21562848)) edges27.val (fineLast 3 21562848))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band27 := storeFineBlock 3 21562848 edges27 flags27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K27 := storedFineWords 9 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K27 := storedFineWords 15 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges28 := savedNatural (fineEdgePacket micro1048576 3 21564896)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags28 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21564896)) edges28.val (fineLast 3 21564896))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band28 := storeFineBlock 3 21564896 edges28 flags28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K28 := storedFineWords 9 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K28 := storedFineWords 15 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges29 := savedNatural (fineEdgePacket micro1048576 3 21566944)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags29 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21566944)) edges29.val (fineLast 3 21566944))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band29 := storeFineBlock 3 21566944 edges29 flags29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K29 := storedFineWords 9 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K29 := storedFineWords 15 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges30 := savedNatural (fineEdgePacket micro1048576 3 21568992)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags30 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21568992)) edges30.val (fineLast 3 21568992))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band30 := storeFineBlock 3 21568992 edges30 flags30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K30 := storedFineWords 9 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K30 := storedFineWords 15 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.edges31 := savedNatural (fineEdgePacket micro1048576 3 21571040)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.flags31 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21571040)) edges31.val (fineLast 3 21571040))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.band31 := storeFineBlock 3 21571040 edges31 flags31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words9K31 := storedFineWords 9 band31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages268Details.words15K31 := storedFineWords 15 band31

noncomputable def fineVerified9P268 : AtomPage9 268 := finePage9 268 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K16 words9K17) (joinFineWords words9K18 words9K19)) (joinFineWords (joinFineWords words9K20 words9K21) (joinFineWords words9K22 words9K23))) (joinFineWords (joinFineWords (joinFineWords words9K24 words9K25) (joinFineWords words9K26 words9K27)) (joinFineWords (joinFineWords words9K28 words9K29) (joinFineWords words9K30 words9K31)))))

noncomputable def fineVerified15P268 : GridPage atomGrid15 268 := finePage15 268 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K16 words15K17) (joinFineWords words15K18 words15K19)) (joinFineWords (joinFineWords words15K20 words15K21) (joinFineWords words15K22 words15K23))) (joinFineWords (joinFineWords (joinFineWords words15K24 words15K25) (joinFineWords words15K26 words15K27)) (joinFineWords (joinFineWords words15K28 words15K29) (joinFineWords words15K30 words15K31)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages67Details
end SourceFineAtomPages67Details
open SourceFineAtomPages67Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 8334816)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8334816)) edges0.val (fineLast 6 8334816))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.band0 := storeFineBlock 6 8334816 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 8351200)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8351200)) edges1.val (fineLast 6 8351200))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.band1 := storeFineBlock 6 8351200 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 8367584)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8367584)) edges2.val (fineLast 6 8367584))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.band2 := storeFineBlock 6 8367584 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 8383968)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8383968)) edges3.val (fineLast 6 8383968))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.band3 := storeFineBlock 6 8383968 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages67Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P67 : AtomPage9 67 := finePage9 67 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P67 : GridPage atomGrid15 67 := finePage15 67 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages68Details
end SourceFineAtomPages68Details
open SourceFineAtomPages68Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 8400352)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8400352)) edges0.val (fineLast 6 8400352))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.band0 := storeFineBlock 6 8400352 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 8416736)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8416736)) edges1.val (fineLast 6 8416736))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.band1 := storeFineBlock 6 8416736 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 8433120)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8433120)) edges2.val (fineLast 6 8433120))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.band2 := storeFineBlock 6 8433120 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 8449504)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8449504)) edges3.val (fineLast 6 8449504))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.band3 := storeFineBlock 6 8449504 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages68Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P68 : AtomPage9 68 := finePage9 68 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P68 : GridPage atomGrid15 68 := finePage15 68 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages79Details
end SourceFineAtomPages79Details
open SourceFineAtomPages79Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 9121248)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9121248)) edges0.val (fineLast 6 9121248))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.band0 := storeFineBlock 6 9121248 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 9137632)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9137632)) edges1.val (fineLast 6 9137632))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.band1 := storeFineBlock 6 9137632 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 9154016)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9154016)) edges2.val (fineLast 6 9154016))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.band2 := storeFineBlock 6 9154016 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 9170400)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9170400)) edges3.val (fineLast 6 9170400))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.band3 := storeFineBlock 6 9170400 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages79Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P79 : AtomPage9 79 := finePage9 79 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P79 : GridPage atomGrid15 79 := finePage15 79 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages94Details
end SourceFineAtomPages94Details
open SourceFineAtomPages94Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 10104288)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10104288)) edges0.val (fineLast 6 10104288))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.band0 := storeFineBlock 6 10104288 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 10120672)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10120672)) edges1.val (fineLast 6 10120672))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.band1 := storeFineBlock 6 10120672 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 10137056)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10137056)) edges2.val (fineLast 6 10137056))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.band2 := storeFineBlock 6 10137056 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 10153440)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10153440)) edges3.val (fineLast 6 10153440))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.band3 := storeFineBlock 6 10153440 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages94Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P94 : AtomPage9 94 := finePage9 94 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P94 : GridPage atomGrid15 94 := finePage15 94 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

theorem sampledBefore {R : ℕ+} {q k : ℕ} {g : Grid R q} (r : GridRow g k)
    (c j depth len : ℕ) (u : Bool) (strict : j+1 < k*g.base) (before : j+4*len+1 ≤ k*g.base) :
    sampledGridWord r c j depth len u=0 := by
  unfold sampledGridWord
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_left before]

def widenedTarget {R : ℕ+} (l : BandLayout R) (scan : ScanRoom l) {w φ e : ℕ}
    {slope budget : ℕ → ℕ} {off : Bool → ℕ → ℤ} {p : Fin 4} {s : Fin 3} {u : Bool}
    (target : {v : ℕ // v=phaseCover l w φ e slope budget off p s u})
    (small : 96 ≤ w) (wide : w ≤ 104) (room : l.length p s+1 ≤ 2^(wordDepth l p s)) :
    {v : ℕ // v=phaseCover l 104 φ e slope budget off p s u} := by
  refine ⟨widenPhase w (wordDepth l p s) target.val,?_⟩
  rw [target.property]
  exact widenPhase_eq l scan small wide _ _ _ _ _ p s u room

theorem windowSigns {R : ℕ+} {q c φ e : ℕ} {g : Grid R q} {l : BandLayout R}
    {slope budget : ℕ → ℕ} {off : Bool → ℕ → ℤ} (b : LayoutBatches g l c)
    (p : Fin 4) (s : Fin 3) (u : Bool)
    (target : {v : ℕ // v=phaseCover l 104 φ e slope budget off p s u})
    (values : Fin 7 → Bool → ℕ) (agree : ∀ m v, values m v=(b p s).data m v)
    (ok : signedWordCheck u 104 (l.length p s+1) target.val
      (sideWord values u false) (sideWord values u true)=true) :
    FastGridCheck b φ e slope budget off p s u := by
  rw [show values=(b p s).data from funext fun m => funext (agree m),target.property] at ok
  exact ok

theorem signsOfGridFamily {R : ℕ+} {q c φ e : ℕ} {g : Grid R q} {l : BandLayout R}
    {slope budget : ℕ → ℕ} {off : Bool → ℕ → ℤ} (room : LayoutRoom g l)
    (family : GridFamily g) (hc : c < g.group.count) (p : Fin 4) (s : Fin 3) (u : Bool)
    (target : {v : ℕ // v=phaseCover l 104 φ e slope budget off p s u})
    (values : Fin 7 → Bool → ℕ)
    (agree : ∀ m v, values m v=sampledGridWord (family.rows m) c (l.firstBin p s)
      (wordDepth l p s) (l.length p s) v)
    (ok : signedWordCheck u 104 (l.length p s+1) target.val
      (sideWord values u false) (sideWord values u true)=true) :
    FastGridCheck (buildLayoutBatch room family hc) φ e slope budget off p s u :=
  windowSigns (buildLayoutBatch room family hc) p s u target values agree ok

theorem windowWord {R : ℕ+} {q c φ e : ℕ} {g : Grid R q} {l : BandLayout R}
    {slope budget : ℕ → ℕ} {off : Bool → ℕ → ℤ} (b : LayoutBatches g l c)
    (p : Fin 4) (s : Fin 3) (u : Bool)
    (target : {v : ℕ // v=phaseCover l 104 φ e slope budget off p s u})
    (ok : signedWordCheck u 104 (l.length p s+1) target.val
      (sideWord (b p s).data u false) (sideWord (b p s).data u true)=true) :
    FastGridCheck b φ e slope budget off p s u :=
  windowSigns b p s u target (b p s).data (fun _ _ => rfl) ok

end Goldbach.SmallCompositeAP.SortedRows
end

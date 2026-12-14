import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources118
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources12
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources120
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources126
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources18
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources19
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources23
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources25
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources26
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources29
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources32
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources33
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources35
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources4
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources5
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources50
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources63

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def plan : GroupProduct residueMap15 where
  points := 10
  denominator := 8
  positive := by decide
  evaluate := evaluate
  recover := recover
  basis c := by
    change Fin 8 at c
    fin_cases c
    · exact basis0
    · exact basis1
    · exact basis2
    · exact basis3
    · exact basis4
    · exact basis5
    · exact basis6
    · exact basis7

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic15
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C0P0D9Details
end SourceFineClass15C0P0D9Details
open SourceFineClass15C0P0D9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C0P0D9Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 0 9 :=
  (((((fineClass15C0P0D4).join (fineClass15C0P16D4)).join ((fineClass15C0P32D4).join (fineClass15C0P48D4))).join (((fineClass15C0P64D4).join (fineClass15C0P80D4)).join ((fineClass15C0P96D4).join (fineClass15C0P112D4)))).join ((((fineClass15C0P128D4).join (fineClass15C0P144D4)).join ((fineClass15C0P160D4).join (fineClass15C0P176D4))).join (((fineClass15C0P192D4).join (fineClass15C0P208D4)).join ((fineClass15C0P224D4).join (fineClass15C0P240D4))))).join (((((fineClass15C0P256D4).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 0) 272 4 (by decide))).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 0) 288 5 (by decide))).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 0) 320 6 (by decide))).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 0) 384 7 (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C0P0D9 : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 0 9 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C2P0D9Details
end SourceFineClass15C2P0D9Details
open SourceFineClass15C2P0D9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C2P0D9Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 0 9 :=
  (((((fineClass15C2P0D4).join (fineClass15C2P16D4)).join ((fineClass15C2P32D4).join (fineClass15C2P48D4))).join (((fineClass15C2P64D4).join (fineClass15C2P80D4)).join ((fineClass15C2P96D4).join (fineClass15C2P112D4)))).join ((((fineClass15C2P128D4).join (fineClass15C2P144D4)).join ((fineClass15C2P160D4).join (fineClass15C2P176D4))).join (((fineClass15C2P192D4).join (fineClass15C2P208D4)).join ((fineClass15C2P224D4).join (fineClass15C2P240D4))))).join (((((fineClass15C2P256D4).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 2) 272 4 (by decide))).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 2) 288 5 (by decide))).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 2) 320 6 (by decide))).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 2) 384 7 (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C2P0D9 : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 0 9 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C4P0D9Details
end SourceFineClass15C4P0D9Details
open SourceFineClass15C4P0D9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C4P0D9Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 0 9 :=
  (((((fineClass15C4P0D4).join (fineClass15C4P16D4)).join ((fineClass15C4P32D4).join (fineClass15C4P48D4))).join (((fineClass15C4P64D4).join (fineClass15C4P80D4)).join ((fineClass15C4P96D4).join (fineClass15C4P112D4)))).join ((((fineClass15C4P128D4).join (fineClass15C4P144D4)).join ((fineClass15C4P160D4).join (fineClass15C4P176D4))).join (((fineClass15C4P192D4).join (fineClass15C4P208D4)).join ((fineClass15C4P224D4).join (fineClass15C4P240D4))))).join (((((fineClass15C4P256D4).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 4) 272 4 (by decide))).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 4) 288 5 (by decide))).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 4) 320 6 (by decide))).join (FineResidueColumn.empty 15 (SortedRows.grid15.group.residue 4) 384 7 (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C4P0D9 : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 0 9 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry15P0S0 : regionSpec15.fullGeometry 0 0 :=
  geo1048576_0_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase15P0S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤341465)
    (value : {v : ℕ // v=(regionSpec15.evaluateLocal 0 2 u regionGeometry15P0S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec15.evaluateLocal 0 2 u regionGeometry15P0S2 d a h).withValue value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower0 := store false 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower4096 := store false 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower8192 := store false 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower12288 := store false 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower16384 := store false 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower20480 := store false 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower24576 := store false 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower28672 := store false 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower32768 := store false 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower36864 := store false 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower40960 := store false 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower45056 := store false 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower49152 := store false 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower53248 := store false 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower57344 := store false 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower61440 := store false 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65536 := store false 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower69632 := store false 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower73728 := store false 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower77824 := store false 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower81920 := store false 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower86016 := store false 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower90112 := store false 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower94208 := store false 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower98304 := store false 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower102400 := store false 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower106496 := store false 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower110592 := store false 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower114688 := store false 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower118784 := store false 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower122880 := store false 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower126976 := store false 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower131072 := store false 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower135168 := store false 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower139264 := store false 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower143360 := store false 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower147456 := store false 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower151552 := store false 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower155648 := store false 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower159744 := store false 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower163840 := store false 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower167936 := store false 167936 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower172032 := store false 172032 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower176128 := store false 176128 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower180224 := store false 180224 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower184320 := store false 184320 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower188416 := store false 188416 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower192512 := store false 192512 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower196608 := store false 196608 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower200704 := store false 200704 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower204800 := store false 204800 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower208896 := store false 208896 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower212992 := store false 212992 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower217088 := store false 217088 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower221184 := store false 221184 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower225280 := store false 225280 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower229376 := store false 229376 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower233472 := store false 233472 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower237568 := store false 237568 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower241664 := store false 241664 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower245760 := store false 245760 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower249856 := store false 249856 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower253952 := store false 253952 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower258048 := store false 258048 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower262144 := store false 262144 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower266240 := store false 266240 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower270336 := store false 270336 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower274432 := store false 274432 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower278528 := store false 278528 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower282624 := store false 282624 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower286720 := store false 286720 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower290816 := store false 290816 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower294912 := store false 294912 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower299008 := store false 299008 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower303104 := store false 303104 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower307200 := store false 307200 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower311296 := store false 311296 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower315392 := store false 315392 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower319488 := store false 319488 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower323584 := store false 323584 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower327680 := store false 327680 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower331776 := store false 331776 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower335872 := store false 335872 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower339968 := store false 339968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower340992 := store false 340992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower341248 := store false 341248 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower341376 := store false 341376 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower341440 := store false 341440 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower341456 := store false 341456 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower341464 := store false 341464 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec15.width (regionSpec15.cell 0 2 false) 0 341465 :=
  ((((((lower0).join (lower4096)).join ((lower8192).join ((lower12288).join (lower16384)))).join (((lower20480).join ((lower24576).join (lower28672))).join ((lower32768).join ((lower36864).join (lower40960))))).join ((((lower45056).join (lower49152)).join ((lower53248).join ((lower57344).join (lower61440)))).join (((lower65536).join ((lower69632).join (lower73728))).join ((lower77824).join ((lower81920).join (lower86016)))))).join (((((lower90112).join (lower94208)).join ((lower98304).join ((lower102400).join (lower106496)))).join (((lower110592).join ((lower114688).join (lower118784))).join ((lower122880).join ((lower126976).join (lower131072))))).join ((((lower135168).join ((lower139264).join (lower143360))).join ((lower147456).join ((lower151552).join (lower155648)))).join (((lower159744).join ((lower163840).join (lower167936))).join ((lower172032).join ((lower176128).join (lower180224))))))).join ((((((lower184320).join (lower188416)).join ((lower192512).join ((lower196608).join (lower200704)))).join (((lower204800).join ((lower208896).join (lower212992))).join ((lower217088).join ((lower221184).join (lower225280))))).join ((((lower229376).join (lower233472)).join ((lower237568).join ((lower241664).join (lower245760)))).join (((lower249856).join ((lower253952).join (lower258048))).join ((lower262144).join ((lower266240).join (lower270336)))))).join (((((lower274432).join (lower278528)).join ((lower282624).join ((lower286720).join (lower290816)))).join (((lower294912).join ((lower299008).join (lower303104))).join ((lower307200).join ((lower311296).join (lower315392))))).join ((((lower319488).join ((lower323584).join (lower327680))).join ((lower331776).join ((lower335872).join (lower339968)))).join (((lower340992).join ((lower341248).join (lower341376))).join ((lower341440).join ((lower341456).join (lower341464)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper0 := store true 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper4096 := store true 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper8192 := store true 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper12288 := store true 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper16384 := store true 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper20480 := store true 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper24576 := store true 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper28672 := store true 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper32768 := store true 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper36864 := store true 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper40960 := store true 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper45056 := store true 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper49152 := store true 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper53248 := store true 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper57344 := store true 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper61440 := store true 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65536 := store true 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper69632 := store true 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper73728 := store true 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper77824 := store true 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper81920 := store true 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper86016 := store true 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper90112 := store true 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper94208 := store true 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper98304 := store true 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper102400 := store true 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper106496 := store true 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper110592 := store true 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper114688 := store true 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper118784 := store true 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper122880 := store true 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper126976 := store true 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper131072 := store true 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper135168 := store true 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper139264 := store true 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper143360 := store true 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper147456 := store true 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper151552 := store true 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper155648 := store true 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper159744 := store true 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper163840 := store true 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper167936 := store true 167936 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper172032 := store true 172032 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper176128 := store true 176128 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper180224 := store true 180224 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper184320 := store true 184320 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper188416 := store true 188416 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper192512 := store true 192512 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper196608 := store true 196608 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper200704 := store true 200704 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper204800 := store true 204800 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper208896 := store true 208896 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper212992 := store true 212992 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper217088 := store true 217088 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper221184 := store true 221184 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper225280 := store true 225280 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper229376 := store true 229376 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper233472 := store true 233472 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper237568 := store true 237568 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper241664 := store true 241664 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper245760 := store true 245760 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper249856 := store true 249856 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper253952 := store true 253952 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper258048 := store true 258048 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper262144 := store true 262144 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper266240 := store true 266240 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper270336 := store true 270336 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper274432 := store true 274432 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper278528 := store true 278528 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper282624 := store true 282624 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper286720 := store true 286720 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper290816 := store true 290816 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper294912 := store true 294912 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper299008 := store true 299008 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper303104 := store true 303104 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper307200 := store true 307200 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper311296 := store true 311296 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper315392 := store true 315392 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper319488 := store true 319488 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper323584 := store true 323584 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper327680 := store true 327680 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper331776 := store true 331776 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper335872 := store true 335872 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper339968 := store true 339968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper340992 := store true 340992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper341248 := store true 341248 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper341376 := store true 341376 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper341440 := store true 341440 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper341456 := store true 341456 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper341464 := store true 341464 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec15.width (regionSpec15.cell 0 2 true) 0 341465 :=
  ((((((upper0).join (upper4096)).join ((upper8192).join ((upper12288).join (upper16384)))).join (((upper20480).join ((upper24576).join (upper28672))).join ((upper32768).join ((upper36864).join (upper40960))))).join ((((upper45056).join (upper49152)).join ((upper53248).join ((upper57344).join (upper61440)))).join (((upper65536).join ((upper69632).join (upper73728))).join ((upper77824).join ((upper81920).join (upper86016)))))).join (((((upper90112).join (upper94208)).join ((upper98304).join ((upper102400).join (upper106496)))).join (((upper110592).join ((upper114688).join (upper118784))).join ((upper122880).join ((upper126976).join (upper131072))))).join ((((upper135168).join ((upper139264).join (upper143360))).join ((upper147456).join ((upper151552).join (upper155648)))).join (((upper159744).join ((upper163840).join (upper167936))).join ((upper172032).join ((upper176128).join (upper180224))))))).join ((((((upper184320).join (upper188416)).join ((upper192512).join ((upper196608).join (upper200704)))).join (((upper204800).join ((upper208896).join (upper212992))).join ((upper217088).join ((upper221184).join (upper225280))))).join ((((upper229376).join (upper233472)).join ((upper237568).join ((upper241664).join (upper245760)))).join (((upper249856).join ((upper253952).join (upper258048))).join ((upper262144).join ((upper266240).join (upper270336)))))).join (((((upper274432).join (upper278528)).join ((upper282624).join ((upper286720).join (upper290816)))).join (((upper294912).join ((upper299008).join (upper303104))).join ((upper307200).join ((upper311296).join (upper315392))))).join ((((upper319488).join ((upper323584).join (upper327680))).join ((upper331776).join ((upper335872).join (upper339968)))).join (((upper340992).join ((upper341248).join (upper341376))).join ((upper341440).join ((upper341456).join (upper341464)))))))

end Phase15P0S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue15_0_2_false : {v : ℕ // v=phaseCover bandLayout1048576 104 8 177 uniformTable15.slope uniformTable15.budget uniformTable15.offset 0 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout1048576 phaseRoom1048576 _ _ _ (by decide) _ _ _ 0 2 false Phase15P0S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue15_0_2_true : {v : ℕ // v=phaseCover bandLayout1048576 104 8 177 uniformTable15.slope uniformTable15.budget uniformTable15.offset 0 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout1048576 phaseRoom1048576 _ _ _ (by decide) _ _ _ 0 2 true Phase15P0S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase15P1S0Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤262132)
    (value : {v : ℕ // v=(regionSpec15.evaluateLocal 1 0 u regionGeometry15P1S0 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec15.evaluateLocal 1 0 u regionGeometry15P1S0 d a h).withValue value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower0 := store false 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower4096 := store false 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower8192 := store false 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower12288 := store false 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower16384 := store false 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower20480 := store false 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower24576 := store false 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower28672 := store false 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower32768 := store false 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower36864 := store false 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower40960 := store false 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower45056 := store false 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower49152 := store false 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower53248 := store false 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower57344 := store false 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower61440 := store false 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65536 := store false 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower69632 := store false 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower73728 := store false 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower77824 := store false 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower81920 := store false 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower86016 := store false 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower90112 := store false 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower94208 := store false 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower98304 := store false 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower102400 := store false 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower106496 := store false 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower110592 := store false 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower114688 := store false 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower118784 := store false 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower122880 := store false 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower126976 := store false 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower131072 := store false 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower135168 := store false 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower139264 := store false 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower143360 := store false 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower147456 := store false 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower151552 := store false 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower155648 := store false 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower159744 := store false 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower163840 := store false 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower167936 := store false 167936 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower172032 := store false 172032 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower176128 := store false 176128 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower180224 := store false 180224 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower184320 := store false 184320 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower188416 := store false 188416 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower192512 := store false 192512 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower196608 := store false 196608 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower200704 := store false 200704 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower204800 := store false 204800 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower208896 := store false 208896 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower212992 := store false 212992 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower217088 := store false 217088 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower221184 := store false 221184 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower225280 := store false 225280 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower229376 := store false 229376 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower233472 := store false 233472 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower237568 := store false 237568 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower241664 := store false 241664 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower245760 := store false 245760 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower249856 := store false 249856 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower253952 := store false 253952 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower258048 := store false 258048 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower260096 := store false 260096 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower261120 := store false 261120 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower261632 := store false 261632 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower261888 := store false 261888 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower262016 := store false 262016 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower262080 := store false 262080 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower262112 := store false 262112 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower262128 := store false 262128 2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec15.width (regionSpec15.cell 1 0 false) 0 262132 :=
  ((((((lower0).join (lower4096)).join ((lower8192).join (lower12288))).join (((lower16384).join (lower20480)).join ((lower24576).join ((lower28672).join (lower32768))))).join ((((lower36864).join (lower40960)).join ((lower45056).join (lower49152))).join (((lower53248).join (lower57344)).join ((lower61440).join ((lower65536).join (lower69632)))))).join (((((lower73728).join (lower77824)).join ((lower81920).join (lower86016))).join (((lower90112).join (lower94208)).join ((lower98304).join ((lower102400).join (lower106496))))).join ((((lower110592).join (lower114688)).join ((lower118784).join (lower122880))).join (((lower126976).join (lower131072)).join ((lower135168).join ((lower139264).join (lower143360))))))).join ((((((lower147456).join (lower151552)).join ((lower155648).join (lower159744))).join (((lower163840).join (lower167936)).join ((lower172032).join ((lower176128).join (lower180224))))).join ((((lower184320).join (lower188416)).join ((lower192512).join (lower196608))).join (((lower200704).join (lower204800)).join ((lower208896).join ((lower212992).join (lower217088)))))).join (((((lower221184).join (lower225280)).join ((lower229376).join (lower233472))).join (((lower237568).join (lower241664)).join ((lower245760).join ((lower249856).join (lower253952))))).join ((((lower258048).join (lower260096)).join ((lower261120).join (lower261632))).join (((lower261888).join (lower262016)).join ((lower262080).join ((lower262112).join (lower262128)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper0 := store true 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper4096 := store true 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper8192 := store true 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper12288 := store true 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper16384 := store true 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper20480 := store true 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper24576 := store true 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper28672 := store true 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper32768 := store true 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper36864 := store true 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper40960 := store true 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper45056 := store true 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper49152 := store true 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper53248 := store true 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper57344 := store true 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper61440 := store true 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65536 := store true 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper69632 := store true 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper73728 := store true 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper77824 := store true 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper81920 := store true 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper86016 := store true 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper90112 := store true 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper94208 := store true 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper98304 := store true 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper102400 := store true 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper106496 := store true 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper110592 := store true 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper114688 := store true 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper118784 := store true 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper122880 := store true 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper126976 := store true 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper131072 := store true 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper135168 := store true 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper139264 := store true 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper143360 := store true 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper147456 := store true 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper151552 := store true 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper155648 := store true 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper159744 := store true 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper163840 := store true 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper167936 := store true 167936 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper172032 := store true 172032 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper176128 := store true 176128 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper180224 := store true 180224 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper184320 := store true 184320 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper188416 := store true 188416 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper192512 := store true 192512 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper196608 := store true 196608 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper200704 := store true 200704 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper204800 := store true 204800 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper208896 := store true 208896 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper212992 := store true 212992 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper217088 := store true 217088 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper221184 := store true 221184 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper225280 := store true 225280 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper229376 := store true 229376 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper233472 := store true 233472 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper237568 := store true 237568 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper241664 := store true 241664 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper245760 := store true 245760 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper249856 := store true 249856 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper253952 := store true 253952 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper258048 := store true 258048 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper260096 := store true 260096 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper261120 := store true 261120 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper261632 := store true 261632 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper261888 := store true 261888 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper262016 := store true 262016 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper262080 := store true 262080 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper262112 := store true 262112 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper262128 := store true 262128 2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec15.width (regionSpec15.cell 1 0 true) 0 262132 :=
  ((((((upper0).join (upper4096)).join ((upper8192).join (upper12288))).join (((upper16384).join (upper20480)).join ((upper24576).join ((upper28672).join (upper32768))))).join ((((upper36864).join (upper40960)).join ((upper45056).join (upper49152))).join (((upper53248).join (upper57344)).join ((upper61440).join ((upper65536).join (upper69632)))))).join (((((upper73728).join (upper77824)).join ((upper81920).join (upper86016))).join (((upper90112).join (upper94208)).join ((upper98304).join ((upper102400).join (upper106496))))).join ((((upper110592).join (upper114688)).join ((upper118784).join (upper122880))).join (((upper126976).join (upper131072)).join ((upper135168).join ((upper139264).join (upper143360))))))).join ((((((upper147456).join (upper151552)).join ((upper155648).join (upper159744))).join (((upper163840).join (upper167936)).join ((upper172032).join ((upper176128).join (upper180224))))).join ((((upper184320).join (upper188416)).join ((upper192512).join (upper196608))).join (((upper200704).join (upper204800)).join ((upper208896).join ((upper212992).join (upper217088)))))).join (((((upper221184).join (upper225280)).join ((upper229376).join (upper233472))).join (((upper237568).join (upper241664)).join ((upper245760).join ((upper249856).join (upper253952))))).join ((((upper258048).join (upper260096)).join ((upper261120).join (upper261632))).join (((upper261888).join (upper262016)).join ((upper262080).join ((upper262112).join (upper262128)))))))

end Phase15P1S0Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue15_1_0_false : {v : ℕ // v=phaseCover bandLayout1048576 104 8 177 uniformTable15.slope uniformTable15.budget uniformTable15.offset 1 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout1048576 phaseRoom1048576 _ _ _ (by decide) _ _ _ 1 0 false Phase15P1S0Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue15_1_0_true : {v : ℕ // v=phaseCover bandLayout1048576 104 8 177 uniformTable15.slope uniformTable15.budget uniformTable15.offset 1 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout1048576 phaseRoom1048576 _ _ _ (by decide) _ _ _ 1 0 true Phase15P1S0Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry15P3S0 : regionSpec15.fullGeometry 3 0 :=
  geo1048576_3_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry15P2S0 : regionSpec15.fullGeometry 2 0 :=
  geo1048576_2_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry15P2S2 : regionSpec15.fullGeometry 2 2 :=
  geo1048576_2_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.ScalarLayers

namespace SourceFineFirstRow15Details
end SourceFineFirstRow15Details
open SourceFineFirstRow15Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow15Details.value0 : {n : ℕ // n=trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C0P0D9.data} := ⟨trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C0P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow15Details.value1 : {n : ℕ // n=trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C1P0D9.data} := ⟨trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C1P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow15Details.value2 : {n : ℕ // n=trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C2P0D9.data} := ⟨trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C2P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow15Details.value3 : {n : ℕ // n=trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C3P0D9.data} := ⟨trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C3P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow15Details.value4 : {n : ℕ // n=trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C4P0D9.data} := ⟨trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C4P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow15Details.value5 : {n : ℕ // n=trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C5P0D9.data} := ⟨trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C5P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow15Details.value6 : {n : ℕ // n=trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C6P0D9.data} := ⟨trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C6P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow15Details.value7 : {n : ℕ // n=trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C7P0D9.data} := ⟨trim 26 (SortedRows.gridSpan SortedRows.grid15 1) fineClass15C7P0D9.data, rfl⟩

private noncomputable def SourceFineFirstRow15Details.words : ℕ → ℕ
  | 0 => value0.val
  | 1 => value1.val
  | 2 => value2.val
  | 3 => value3.val
  | 4 => value4.val
  | 5 => value5.val
  | 6 => value6.val
  | 7 => value7.val
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineFirstRow15 : SortedRows.GridRow SortedRows.grid15 1 where
  data := words
  valid
    | 0,h => by rw [show words 0=_ from value0.property]; exact fineClass15C0P0D9.exact15 h
    | 1,h => by rw [show words 1=_ from value1.property]; exact fineClass15C1P0D9.exact15 h
    | 2,h => by rw [show words 2=_ from value2.property]; exact fineClass15C2P0D9.exact15 h
    | 3,h => by rw [show words 3=_ from value3.property]; exact fineClass15C3P0D9.exact15 h
    | 4,h => by rw [show words 4=_ from value4.property]; exact fineClass15C4P0D9.exact15 h
    | 5,h => by rw [show words 5=_ from value5.property]; exact fineClass15C5P0D9.exact15 h
    | 6,h => by rw [show words 6=_ from value6.property]; exact fineClass15C6P0D9.exact15 h
    | 7,h => by rw [show words 7=_ from value7.property]; exact fineClass15C7P0D9.exact15 h
    | c+8,h => False.elim (by change c+8 < 8 at h; omega)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock15P0S0G3Details
end SourceIntervalBlock15P0S0G3Details
open SourceIntervalBlock15P0S0G3Details

private noncomputable def SourceIntervalBlock15P0S0G3Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec15.evaluateLocal 0 0 u regionGeometry15P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partFalse0 := (block false 98304 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partFalse1 := (block false 102400 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partFalse2 := (block false 106496 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partFalse3 := (block false 110592 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partFalse4 := (block false 114688 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partFalse5 := (block false 118784 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partFalse6 := (block false 122880 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partFalse7 := (block false 126976 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock15P0S0G3False : TargetPiece regionSpec15.width (regionSpec15.cell 0 0 false) 98304 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partTrue0 := (block true 98304 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partTrue1 := (block true 102400 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partTrue2 := (block true 106496 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partTrue3 := (block true 110592 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partTrue4 := (block true 114688 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partTrue5 := (block true 118784 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partTrue6 := (block true 122880 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G3Details.partTrue7 := (block true 126976 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock15P0S0G3True : TargetPiece regionSpec15.width (regionSpec15.cell 0 0 true) 98304 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock15P0S0G5Details
end SourceIntervalBlock15P0S0G5Details
open SourceIntervalBlock15P0S0G5Details

private noncomputable def SourceIntervalBlock15P0S0G5Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec15.evaluateLocal 0 0 u regionGeometry15P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partFalse0 := (block false 163840 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partFalse1 := (block false 167936 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partFalse2 := (block false 172032 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partFalse3 := (block false 176128 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partFalse4 := (block false 180224 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partFalse5 := (block false 184320 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partFalse6 := (block false 188416 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partFalse7 := (block false 192512 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock15P0S0G5False : TargetPiece regionSpec15.width (regionSpec15.cell 0 0 false) 163840 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partTrue0 := (block true 163840 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partTrue1 := (block true 167936 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partTrue2 := (block true 172032 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partTrue3 := (block true 176128 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partTrue4 := (block true 180224 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partTrue5 := (block true 184320 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partTrue6 := (block true 188416 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G5Details.partTrue7 := (block true 192512 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock15P0S0G5True : TargetPiece regionSpec15.width (regionSpec15.cell 0 0 true) 163840 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock15P0S0G7Details
end SourceIntervalBlock15P0S0G7Details
open SourceIntervalBlock15P0S0G7Details

private noncomputable def SourceIntervalBlock15P0S0G7Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec15.evaluateLocal 0 0 u regionGeometry15P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partFalse0 := (block false 229376 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partFalse1 := (block false 233472 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partFalse2 := (block false 237568 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partFalse3 := (block false 241664 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partFalse4 := (block false 245760 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partFalse5 := (block false 249856 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partFalse6 := (block false 253952 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partFalse7 := (block false 258048 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock15P0S0G7False : TargetPiece regionSpec15.width (regionSpec15.cell 0 0 false) 229376 30720 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partTrue0 := (block true 229376 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partTrue1 := (block true 233472 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partTrue2 := (block true 237568 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partTrue3 := (block true 241664 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partTrue4 := (block true 245760 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partTrue5 := (block true 249856 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partTrue6 := (block true 253952 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G7Details.partTrue7 := (block true 258048 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock15P0S0G7True : TargetPiece regionSpec15.width (regionSpec15.cell 0 0 true) 229376 30720 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock15P0S0G8Details
end SourceIntervalBlock15P0S0G8Details
open SourceIntervalBlock15P0S0G8Details

private noncomputable def SourceIntervalBlock15P0S0G8Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec15.evaluateLocal 0 0 u regionGeometry15P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partFalse0 := (block false 260096 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partFalse1 := (block false 261120 9 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partFalse2 := (block false 261632 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partFalse3 := (block false 261888 7 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partFalse4 := (block false 262016 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partFalse5 := (block false 262080 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partFalse6 := (block false 262112 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partFalse7 := (block false 262128 2 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock15P0S0G8False : TargetPiece regionSpec15.width (regionSpec15.cell 0 0 false) 260096 2036 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partTrue0 := (block true 260096 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partTrue1 := (block true 261120 9 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partTrue2 := (block true 261632 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partTrue3 := (block true 261888 7 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partTrue4 := (block true 262016 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partTrue5 := (block true 262080 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partTrue6 := (block true 262112 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock15P0S0G8Details.partTrue7 := (block true 262128 2 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock15P0S0G8True : TargetPiece regionSpec15.width (regionSpec15.cell 0 0 true) 260096 2036 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase15P3S0Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤262132)
    (value : {v : ℕ // v=(regionSpec15.evaluateLocal 3 0 u regionGeometry15P3S0 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec15.evaluateLocal 3 0 u regionGeometry15P3S0 d a h).withValue value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower0 := store false 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower4096 := store false 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower8192 := store false 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower12288 := store false 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower16384 := store false 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower20480 := store false 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower24576 := store false 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower28672 := store false 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower32768 := store false 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower36864 := store false 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower40960 := store false 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower45056 := store false 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower49152 := store false 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower53248 := store false 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower57344 := store false 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower61440 := store false 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65536 := store false 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower69632 := store false 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower73728 := store false 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower77824 := store false 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower81920 := store false 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower86016 := store false 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower90112 := store false 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower94208 := store false 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower98304 := store false 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower102400 := store false 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower106496 := store false 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower110592 := store false 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower114688 := store false 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower118784 := store false 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower122880 := store false 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower126976 := store false 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower131072 := store false 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower135168 := store false 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower139264 := store false 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower143360 := store false 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower147456 := store false 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower151552 := store false 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower155648 := store false 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower159744 := store false 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower163840 := store false 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower167936 := store false 167936 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower172032 := store false 172032 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower176128 := store false 176128 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower180224 := store false 180224 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower184320 := store false 184320 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower188416 := store false 188416 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower192512 := store false 192512 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower196608 := store false 196608 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower200704 := store false 200704 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower204800 := store false 204800 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower208896 := store false 208896 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower212992 := store false 212992 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower217088 := store false 217088 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower221184 := store false 221184 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower225280 := store false 225280 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower229376 := store false 229376 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower233472 := store false 233472 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower237568 := store false 237568 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower241664 := store false 241664 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower245760 := store false 245760 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower249856 := store false 249856 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower253952 := store false 253952 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower258048 := store false 258048 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower260096 := store false 260096 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower261120 := store false 261120 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower261632 := store false 261632 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower261888 := store false 261888 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower262016 := store false 262016 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower262080 := store false 262080 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower262112 := store false 262112 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower262128 := store false 262128 2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec15.width (regionSpec15.cell 3 0 false) 0 262132 :=
  ((((((lower0).join (lower4096)).join ((lower8192).join (lower12288))).join (((lower16384).join (lower20480)).join ((lower24576).join ((lower28672).join (lower32768))))).join ((((lower36864).join (lower40960)).join ((lower45056).join (lower49152))).join (((lower53248).join (lower57344)).join ((lower61440).join ((lower65536).join (lower69632)))))).join (((((lower73728).join (lower77824)).join ((lower81920).join (lower86016))).join (((lower90112).join (lower94208)).join ((lower98304).join ((lower102400).join (lower106496))))).join ((((lower110592).join (lower114688)).join ((lower118784).join (lower122880))).join (((lower126976).join (lower131072)).join ((lower135168).join ((lower139264).join (lower143360))))))).join ((((((lower147456).join (lower151552)).join ((lower155648).join (lower159744))).join (((lower163840).join (lower167936)).join ((lower172032).join ((lower176128).join (lower180224))))).join ((((lower184320).join (lower188416)).join ((lower192512).join (lower196608))).join (((lower200704).join (lower204800)).join ((lower208896).join ((lower212992).join (lower217088)))))).join (((((lower221184).join (lower225280)).join ((lower229376).join (lower233472))).join (((lower237568).join (lower241664)).join ((lower245760).join ((lower249856).join (lower253952))))).join ((((lower258048).join (lower260096)).join ((lower261120).join (lower261632))).join (((lower261888).join (lower262016)).join ((lower262080).join ((lower262112).join (lower262128)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper0 := store true 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper4096 := store true 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper8192 := store true 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper12288 := store true 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper16384 := store true 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper20480 := store true 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper24576 := store true 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper28672 := store true 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper32768 := store true 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper36864 := store true 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper40960 := store true 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper45056 := store true 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper49152 := store true 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper53248 := store true 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper57344 := store true 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper61440 := store true 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65536 := store true 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper69632 := store true 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper73728 := store true 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper77824 := store true 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper81920 := store true 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper86016 := store true 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper90112 := store true 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper94208 := store true 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper98304 := store true 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper102400 := store true 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper106496 := store true 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper110592 := store true 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper114688 := store true 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper118784 := store true 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper122880 := store true 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper126976 := store true 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper131072 := store true 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper135168 := store true 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper139264 := store true 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper143360 := store true 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper147456 := store true 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper151552 := store true 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper155648 := store true 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper159744 := store true 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper163840 := store true 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper167936 := store true 167936 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper172032 := store true 172032 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper176128 := store true 176128 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper180224 := store true 180224 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper184320 := store true 184320 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper188416 := store true 188416 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper192512 := store true 192512 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper196608 := store true 196608 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper200704 := store true 200704 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper204800 := store true 204800 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper208896 := store true 208896 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper212992 := store true 212992 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper217088 := store true 217088 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper221184 := store true 221184 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper225280 := store true 225280 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper229376 := store true 229376 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper233472 := store true 233472 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper237568 := store true 237568 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper241664 := store true 241664 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper245760 := store true 245760 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper249856 := store true 249856 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper253952 := store true 253952 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper258048 := store true 258048 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper260096 := store true 260096 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper261120 := store true 261120 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper261632 := store true 261632 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper261888 := store true 261888 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper262016 := store true 262016 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper262080 := store true 262080 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper262112 := store true 262112 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper262128 := store true 262128 2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec15.width (regionSpec15.cell 3 0 true) 0 262132 :=
  ((((((upper0).join (upper4096)).join ((upper8192).join (upper12288))).join (((upper16384).join (upper20480)).join ((upper24576).join ((upper28672).join (upper32768))))).join ((((upper36864).join (upper40960)).join ((upper45056).join (upper49152))).join (((upper53248).join (upper57344)).join ((upper61440).join ((upper65536).join (upper69632)))))).join (((((upper73728).join (upper77824)).join ((upper81920).join (upper86016))).join (((upper90112).join (upper94208)).join ((upper98304).join ((upper102400).join (upper106496))))).join ((((upper110592).join (upper114688)).join ((upper118784).join (upper122880))).join (((upper126976).join (upper131072)).join ((upper135168).join ((upper139264).join (upper143360))))))).join ((((((upper147456).join (upper151552)).join ((upper155648).join (upper159744))).join (((upper163840).join (upper167936)).join ((upper172032).join ((upper176128).join (upper180224))))).join ((((upper184320).join (upper188416)).join ((upper192512).join (upper196608))).join (((upper200704).join (upper204800)).join ((upper208896).join ((upper212992).join (upper217088)))))).join (((((upper221184).join (upper225280)).join ((upper229376).join (upper233472))).join (((upper237568).join (upper241664)).join ((upper245760).join ((upper249856).join (upper253952))))).join ((((upper258048).join (upper260096)).join ((upper261120).join (upper261632))).join (((upper261888).join (upper262016)).join ((upper262080).join ((upper262112).join (upper262128)))))))

end Phase15P3S0Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue15_3_0_false : {v : ℕ // v=phaseCover bandLayout1048576 104 8 177 uniformTable15.slope uniformTable15.budget uniformTable15.offset 3 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout1048576 phaseRoom1048576 _ _ _ (by decide) _ _ _ 3 0 false Phase15P3S0Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue15_3_0_true : {v : ℕ // v=phaseCover bandLayout1048576 104 8 177 uniformTable15.slope uniformTable15.budget uniformTable15.offset 3 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout1048576 phaseRoom1048576 _ _ _ (by decide) _ _ _ 3 0 true Phase15P3S0Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def row15_1 : GridRow grid15 1 := fineFirstRow15

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint15D2 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic15.plan (26*gridSpan grid15 2) t row15_1.data row15_1.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T0 := savedNatural (cyclotomicPoint15D2 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T1 := savedNatural (cyclotomicPoint15D2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T2 := savedNatural (cyclotomicPoint15D2 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T3 := savedNatural (cyclotomicPoint15D2 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T4 := savedNatural (cyclotomicPoint15D2 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T5 := savedNatural (cyclotomicPoint15D2 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T6 := savedNatural (cyclotomicPoint15D2 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T7 := savedNatural (cyclotomicPoint15D2 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T8 := savedNatural (cyclotomicPoint15D2 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D2T9 := savedNatural (cyclotomicPoint15D2 9)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples15D2 : ℕ → ℕ
  | 0 => cyclotomicValue15D2T0.val
  | 1 => cyclotomicValue15D2T1.val
  | 2 => cyclotomicValue15D2T2.val
  | 3 => cyclotomicValue15D2T3.val
  | 4 => cyclotomicValue15D2T4.val
  | 5 => cyclotomicValue15D2T5.val
  | 6 => cyclotomicValue15D2T6.val
  | 7 => cyclotomicValue15D2T7.val
  | 8 => cyclotomicValue15D2T8.val
  | 9 => cyclotomicValue15D2T9.val
  | _ => 0

private theorem storedPoints15D2 : ∀ t : Fin 10, cyclotomicSamples15D2 t.val = cyclotomicPoint15D2 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue15D2T0.property
    | ⟨1, _⟩ => cyclotomicValue15D2T1.property
    | ⟨2, _⟩ => cyclotomicValue15D2T2.property
    | ⟨3, _⟩ => cyclotomicValue15D2T3.property
    | ⟨4, _⟩ => cyclotomicValue15D2T4.property
    | ⟨5, _⟩ => cyclotomicValue15D2T5.property
    | ⟨6, _⟩ => cyclotomicValue15D2T6.property
    | ⟨7, _⟩ => cyclotomicValue15D2T7.property
    | ⟨8, _⟩ => cyclotomicValue15D2T8.property
    | ⟨9, _⟩ => cyclotomicValue15D2T9.property
    | ⟨k+10, hk⟩ => False.elim (by change k+10 < 10 at hk; omega)

noncomputable def cyclotomicProduct15D2 : GridRow grid15 2 :=
  GroupProduct.signedRow (grid:=grid15) (a:=1) (b:=1) Cyclotomic15.plan row15_1 row15_1 true (fun _ => rfl) cyclotomicSamples15D2 (fun t ht => storedPoints15D2 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

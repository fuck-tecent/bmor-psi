import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CommonScalar
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources102
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources103
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources105
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources106
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources107
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources108
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources109
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources11
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources115
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources118
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources15
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P0S0G6 : TargetPiece 96 (edgeSequence bandLayout1048576 0 0) 98304 16384 :=
  (compactConsecutiveSlice bandLayout1048576 0 0 98304 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1645
    | 1 => savedPage _ _ _ fourValue1048576D12J1646
    | 2 => savedPage _ _ _ fourValue1048576D12J1647
    | 3 => savedPage _ _ _ fourValue1048576D12J1648
    | 4 => savedPage _ _ _ fourValue1048576D12J1649
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fastEdges262144_3_1 : {v : ℕ // v=phaseEdges bandLayout262144 3 1} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (fastPhaseEdges_eq _ phaseRoom262144 3 1)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C2P16D4Details
end SourceFineClass15C2P16D4Details
open SourceFineClass15C2P16D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C2P16D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 16 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P16 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P17 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P18 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P19 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P20 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P21 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P22 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P23 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P24 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P25 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P26 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P27 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P28 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P29 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P30 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P31 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C2P16D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 16 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C2P64D4Details
end SourceFineClass15C2P64D4Details
open SourceFineClass15C2P64D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C2P64D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 64 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P64 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P65 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P66 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P67 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P68 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P69 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P70 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P71 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P72 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P73 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P74 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P75 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P76 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P77 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P78 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P79 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C2P64D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 64 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C5P32D4Details
end SourceFineClass15C5P32D4Details
open SourceFineClass15C5P32D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C5P32D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 32 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P32 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P33 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P34 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P35 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P36 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P37 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P38 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P39 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P40 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P41 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P42 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P43 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P44 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P45 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P46 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P47 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C5P32D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 32 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C0P128D4Details
end SourceFineClass9C0P128D4Details
open SourceFineClass9C0P128D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C0P128D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 128 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P128 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P129 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P130 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P131 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P132 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P133 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P134 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P135 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P136 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P137 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P138 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P139 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P140 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P141 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P142 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P143 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C0P128D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 128 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C0P192D4Details
end SourceFineClass9C0P192D4Details
open SourceFineClass9C0P192D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C0P192D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 192 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P192 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P193 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P194 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P195 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P196 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P197 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P198 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P199 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P200 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P201 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P202 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P203 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P204 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P205 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P206 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P207 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C0P192D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 192 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C0P208D4Details
end SourceFineClass9C0P208D4Details
open SourceFineClass9C0P208D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C0P208D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 208 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P208 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P209 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P210 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P211 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P212 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P213 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P214 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P215 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P216 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P217 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P218 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P219 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P220 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P221 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P222 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P223 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C0P208D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 208 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C0P224D4Details
end SourceFineClass9C0P224D4Details
open SourceFineClass9C0P224D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C0P224D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 224 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P224 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P225 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P226 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P227 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P228 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P229 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P230 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P231 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P232 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P233 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P234 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P235 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P236 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P237 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P238 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P239 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C0P224D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 224 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C0P240D4Details
end SourceFineClass9C0P240D4Details
open SourceFineClass9C0P240D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C0P240D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 240 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P240 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P241 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P242 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P243 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P244 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P245 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P246 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P247 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P248 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P249 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P250 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P251 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P252 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P253 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P254 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P255 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C0P240D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 240 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C0P256D4Details
end SourceFineClass9C0P256D4Details
open SourceFineClass9C0P256D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C0P256D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 256 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P256 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P257 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P258 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P259 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P260 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P261 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P262 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P263 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P264 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P265 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P266 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P267 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P268 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P269 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P270 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P271 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C0P256D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 256 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C0P80D4Details
end SourceFineClass9C0P80D4Details
open SourceFineClass9C0P80D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C0P80D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 80 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P80 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P81 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P82 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P83 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P84 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P85 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P86 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P87 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P88 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P89 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P90 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P91 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P92 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P93 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P94 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P95 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C0P80D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 80 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C0P96D4Details
end SourceFineClass9C0P96D4Details
open SourceFineClass9C0P96D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C0P96D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 96 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P96 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P97 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P98 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P99 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P100 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P101 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P102 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P103 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P104 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P105 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P106 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P107 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P108 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P109 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P110 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 0)) fineVerified9P111 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C0P96D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 96 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P112D4Details
end SourceFineClass9C1P112D4Details
open SourceFineClass9C1P112D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P112D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 112 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P112 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P113 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P114 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P115 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P116 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P117 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P118 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P119 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P120 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P121 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P122 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P123 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P124 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P125 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P126 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P127 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P112D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 112 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P128D4Details
end SourceFineClass9C1P128D4Details
open SourceFineClass9C1P128D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P128D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 128 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P128 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P129 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P130 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P131 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P132 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P133 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P134 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P135 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P136 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P137 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P138 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P139 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P140 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P141 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P142 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P143 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P128D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 128 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P144D4Details
end SourceFineClass9C1P144D4Details
open SourceFineClass9C1P144D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P144D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 144 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P144 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P145 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P146 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P147 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P148 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P149 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P150 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P151 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P152 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P153 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P154 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P155 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P156 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P157 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P158 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P159 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P144D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 144 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P176D4Details
end SourceFineClass9C1P176D4Details
open SourceFineClass9C1P176D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P176D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 176 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P176 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P177 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P178 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P179 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P180 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P181 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P182 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P183 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P184 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P185 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P186 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P187 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P188 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P189 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P190 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P191 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P176D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 176 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P224D4Details
end SourceFineClass9C1P224D4Details
open SourceFineClass9C1P224D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P224D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 224 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P224 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P225 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P226 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P227 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P228 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P229 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P230 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P231 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P232 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P233 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P234 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P235 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P236 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P237 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P238 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P239 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P224D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 224 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P48D4Details
end SourceFineClass9C1P48D4Details
open SourceFineClass9C1P48D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P48D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 48 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P48 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P49 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P50 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P51 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P52 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P53 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P54 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P55 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P56 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P57 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P58 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P59 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P60 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P61 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P62 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P63 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P48D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 48 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P64D4Details
end SourceFineClass9C1P64D4Details
open SourceFineClass9C1P64D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P64D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 64 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P64 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P65 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P66 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P67 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P68 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P69 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P70 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P71 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P72 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P73 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P74 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P75 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P76 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P77 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P78 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P79 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P64D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 64 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P80D4Details
end SourceFineClass9C1P80D4Details
open SourceFineClass9C1P80D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P80D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 80 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P80 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P81 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P82 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P83 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P84 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P85 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P86 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P87 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P88 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P89 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P90 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P91 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P92 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P93 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P94 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P95 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P80D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 80 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P96D4Details
end SourceFineClass9C1P96D4Details
open SourceFineClass9C1P96D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P96D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 96 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P96 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P97 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P98 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P99 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P100 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P101 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P102 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P103 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P104 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P105 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P106 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P107 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P108 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P109 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P110 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 1)) fineVerified9P111 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P96D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 96 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C2P112D4Details
end SourceFineClass9C2P112D4Details
open SourceFineClass9C2P112D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C2P112D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 112 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P112 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P113 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P114 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P115 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P116 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P117 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P118 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P119 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P120 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P121 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P122 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P123 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P124 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P125 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P126 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P127 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C2P112D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 112 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C2P208D4Details
end SourceFineClass9C2P208D4Details
open SourceFineClass9C2P208D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C2P208D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 208 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P208 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P209 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P210 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P211 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P212 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P213 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P214 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P215 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P216 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P217 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P218 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P219 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P220 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P221 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P222 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P223 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C2P208D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 208 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C2P240D4Details
end SourceFineClass9C2P240D4Details
open SourceFineClass9C2P240D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C2P240D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 240 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P240 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P241 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P242 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P243 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P244 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P245 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P246 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P247 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P248 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P249 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P250 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P251 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P252 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P253 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P254 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P255 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C2P240D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 240 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C2P32D4Details
end SourceFineClass9C2P32D4Details
open SourceFineClass9C2P32D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C2P32D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 32 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P32 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P33 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P34 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P35 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P36 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P37 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P38 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P39 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P40 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P41 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P42 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P43 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P44 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P45 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P46 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P47 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C2P32D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 32 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C2P80D4Details
end SourceFineClass9C2P80D4Details
open SourceFineClass9C2P80D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C2P80D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 80 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P80 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P81 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P82 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P83 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P84 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P85 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P86 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P87 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P88 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P89 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P90 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P91 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P92 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P93 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P94 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P95 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C2P80D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 80 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C2P96D4Details
end SourceFineClass9C2P96D4Details
open SourceFineClass9C2P96D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C2P96D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 96 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P96 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P97 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P98 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P99 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P100 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P101 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P102 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P103 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P104 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P105 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P106 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P107 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P108 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P109 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P110 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 2)) fineVerified9P111 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C2P96D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 96 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P0D4Details
end SourceFineClass9C3P0D4Details
open SourceFineClass9C3P0D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P0D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 0 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P0 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P1 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P2 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P3 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P4 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P5 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P6 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P7 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P8 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P9 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P10 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P11 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P12 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P13 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P14 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P15 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P0D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 0 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P112D4Details
end SourceFineClass9C3P112D4Details
open SourceFineClass9C3P112D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P112D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 112 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P112 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P113 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P114 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P115 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P116 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P117 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P118 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P119 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P120 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P121 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P122 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P123 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P124 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P125 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P126 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P127 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P112D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 112 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P144D4Details
end SourceFineClass9C3P144D4Details
open SourceFineClass9C3P144D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P144D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 144 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P144 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P145 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P146 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P147 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P148 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P149 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P150 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P151 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P152 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P153 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P154 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P155 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P156 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P157 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P158 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P159 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P144D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 144 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P176D4Details
end SourceFineClass9C3P176D4Details
open SourceFineClass9C3P176D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P176D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 176 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P176 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P177 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P178 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P179 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P180 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P181 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P182 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P183 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P184 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P185 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P186 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P187 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P188 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P189 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P190 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P191 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P176D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 176 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P192D4Details
end SourceFineClass9C3P192D4Details
open SourceFineClass9C3P192D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P192D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 192 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P192 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P193 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P194 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P195 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P196 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P197 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P198 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P199 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P200 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P201 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P202 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P203 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P204 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P205 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P206 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P207 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P192D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 192 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P224D4Details
end SourceFineClass9C3P224D4Details
open SourceFineClass9C3P224D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P224D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 224 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P224 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P225 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P226 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P227 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P228 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P229 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P230 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P231 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P232 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P233 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P234 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P235 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P236 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P237 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P238 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P239 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P224D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 224 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P240D4Details
end SourceFineClass9C3P240D4Details
open SourceFineClass9C3P240D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P240D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 240 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P240 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P241 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P242 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P243 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P244 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P245 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P246 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P247 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P248 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P249 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P250 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P251 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P252 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P253 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P254 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P255 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P240D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 240 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P256D4Details
end SourceFineClass9C3P256D4Details
open SourceFineClass9C3P256D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P256D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 256 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P256 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P257 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P258 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P259 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P260 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P261 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P262 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P263 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P264 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P265 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P266 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P267 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P268 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P269 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P270 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P271 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P256D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 256 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P32D4Details
end SourceFineClass9C3P32D4Details
open SourceFineClass9C3P32D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P32D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 32 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P32 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P33 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P34 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P35 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P36 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P37 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P38 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P39 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P40 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P41 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P42 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P43 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P44 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P45 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P46 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P47 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P32D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 32 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P48D4Details
end SourceFineClass9C3P48D4Details
open SourceFineClass9C3P48D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P48D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 48 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P48 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P49 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P50 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P51 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P52 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P53 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P54 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P55 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P56 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P57 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P58 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P59 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P60 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P61 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P62 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P63 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P48D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 48 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P64D4Details
end SourceFineClass9C3P64D4Details
open SourceFineClass9C3P64D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P64D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 64 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P64 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P65 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P66 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P67 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P68 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P69 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P70 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P71 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P72 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P73 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P74 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P75 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P76 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P77 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P78 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P79 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P64D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 64 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P80D4Details
end SourceFineClass9C3P80D4Details
open SourceFineClass9C3P80D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P80D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 80 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P80 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P81 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P82 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P83 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P84 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P85 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P86 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P87 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P88 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P89 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P90 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P91 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P92 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P93 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P94 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 3)) fineVerified9P95 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P80D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 80 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C4P0D4Details
end SourceFineClass9C4P0D4Details
open SourceFineClass9C4P0D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C4P0D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 0 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P0 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P1 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P2 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P3 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P4 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P5 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P6 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P7 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P8 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P9 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P10 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P11 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P12 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P13 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P14 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P15 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C4P0D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 0 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C4P112D4Details
end SourceFineClass9C4P112D4Details
open SourceFineClass9C4P112D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C4P112D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 112 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P112 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P113 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P114 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P115 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P116 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P117 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P118 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P119 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P120 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P121 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P122 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P123 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P124 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P125 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P126 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P127 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C4P112D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 112 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C4P144D4Details
end SourceFineClass9C4P144D4Details
open SourceFineClass9C4P144D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C4P144D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 144 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P144 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P145 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P146 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P147 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P148 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P149 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P150 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P151 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P152 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P153 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P154 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P155 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P156 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P157 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P158 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P159 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C4P144D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 144 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C4P16D4Details
end SourceFineClass9C4P16D4Details
open SourceFineClass9C4P16D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C4P16D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 16 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P16 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P17 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P18 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P19 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P20 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P21 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P22 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P23 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P24 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P25 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P26 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P27 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P28 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P29 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P30 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P31 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C4P16D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 16 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C4P176D4Details
end SourceFineClass9C4P176D4Details
open SourceFineClass9C4P176D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C4P176D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 176 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P176 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P177 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P178 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P179 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P180 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P181 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P182 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P183 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P184 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P185 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P186 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P187 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P188 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P189 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P190 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P191 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C4P176D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 176 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C4P240D4Details
end SourceFineClass9C4P240D4Details
open SourceFineClass9C4P240D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C4P240D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 240 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P240 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P241 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P242 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P243 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P244 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P245 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P246 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P247 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P248 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P249 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P250 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P251 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P252 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P253 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P254 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P255 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C4P240D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 240 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C4P256D4Details
end SourceFineClass9C4P256D4Details
open SourceFineClass9C4P256D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C4P256D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 256 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P256 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P257 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P258 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P259 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P260 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P261 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P262 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P263 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P264 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P265 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P266 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P267 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P268 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P269 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P270 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P271 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C4P256D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 256 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C4P48D4Details
end SourceFineClass9C4P48D4Details
open SourceFineClass9C4P48D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C4P48D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 48 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P48 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P49 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P50 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P51 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P52 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P53 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P54 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P55 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P56 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P57 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P58 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P59 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P60 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P61 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P62 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 4)) fineVerified9P63 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C4P48D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 48 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C5P112D4Details
end SourceFineClass9C5P112D4Details
open SourceFineClass9C5P112D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C5P112D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 112 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P112 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P113 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P114 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P115 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P116 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P117 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P118 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P119 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P120 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P121 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P122 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P123 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P124 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P125 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P126 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P127 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C5P112D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 112 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C5P128D4Details
end SourceFineClass9C5P128D4Details
open SourceFineClass9C5P128D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C5P128D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 128 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P128 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P129 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P130 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P131 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P132 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P133 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P134 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P135 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P136 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P137 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P138 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P139 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P140 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P141 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P142 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P143 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C5P128D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 128 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C5P160D4Details
end SourceFineClass9C5P160D4Details
open SourceFineClass9C5P160D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C5P160D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 160 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P160 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P161 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P162 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P163 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P164 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P165 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P166 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P167 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P168 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P169 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P170 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P171 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P172 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P173 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P174 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P175 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C5P160D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 160 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C5P208D4Details
end SourceFineClass9C5P208D4Details
open SourceFineClass9C5P208D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C5P208D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 208 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P208 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P209 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P210 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P211 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P212 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P213 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P214 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P215 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P216 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P217 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P218 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P219 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P220 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P221 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P222 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P223 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C5P208D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 208 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C5P32D4Details
end SourceFineClass9C5P32D4Details
open SourceFineClass9C5P32D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C5P32D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 32 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P32 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P33 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P34 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P35 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P36 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P37 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P38 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P39 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P40 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P41 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P42 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P43 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P44 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P45 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P46 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P47 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C5P32D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 32 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C5P64D4Details
end SourceFineClass9C5P64D4Details
open SourceFineClass9C5P64D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C5P64D4Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 64 4 :=
  ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P64 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P65 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P66 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P67 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P68 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P69 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P70 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P71 (by decide +kernel))))).join ((((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P72 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P73 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P74 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P75 (by decide +kernel)))).join (((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P76 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P77 (by decide +kernel))).join ((fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P78 (by decide +kernel)).join (fineColumn9 (a:=(PrimePowerAP.Cyclic.res 9 5)) fineVerified9P79 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C5P64D4 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 64 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceGeometryTable524288P2S1Details
end SourceGeometryTable524288P2S1Details
open SourceGeometryTable524288P2S1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P2S1Details.original : GeometryColumns 12 (fun i => phaseLower bandLayout524288 2 1 (0+i)) (fun i => phaseStop bandLayout524288 2 1 (0+i)) :=
  phaseGeometry _ phaseRoom524288 2 1 0 12 (by decide) fastEdges524288_2_1.property (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P2S1Details.numlower : {v : ℕ // v=original.lower} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P2S1Details.numstop : {v : ℕ // v=original.stop} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P2S1Details.numroot : {v : ℕ // v=original.root} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

noncomputable def geo524288_2_1 : GeometryColumns 12 (phaseLower bandLayout524288 2 1) (phaseStop bandLayout524288 2 1) := RegionSpec.atZero (original.memo numlower numstop numroot)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

noncomputable def referenceScalar25 : (m : Fin 7) → ScalarLayers.Scalar 25 (m.val+1)
  | ⟨0,_⟩ => Q25Family.s1
  | ⟨1,_⟩ => Q25Family.s2
  | ⟨2,_⟩ => Q25Family.s3
  | ⟨3,_⟩ => Q25Family.s4
  | ⟨4,_⟩ => Q25Family.s5
  | ⟨5,_⟩ => Q25Family.s6
  | ⟨6,_⟩ => Q25Family.s7
  | ⟨i+7,h⟩ => False.elim (by omega)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C0P0D9Details
end SourceFineClass9C0P0D9Details
open SourceFineClass9C0P0D9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C0P0D9Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 0 9 :=
  (((((fineClass9C0P0D4).join (fineClass9C0P16D4)).join ((fineClass9C0P32D4).join (fineClass9C0P48D4))).join (((fineClass9C0P64D4).join (fineClass9C0P80D4)).join ((fineClass9C0P96D4).join (fineClass9C0P112D4)))).join ((((fineClass9C0P128D4).join (fineClass9C0P144D4)).join ((fineClass9C0P160D4).join (fineClass9C0P176D4))).join (((fineClass9C0P192D4).join (fineClass9C0P208D4)).join ((fineClass9C0P224D4).join (fineClass9C0P240D4))))).join (((((fineClass9C0P256D4).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 0) 272 4 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 0) 288 5 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 0) 320 6 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 0) 384 7 (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C0P0D9 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 0) 0 9 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C1P0D9Details
end SourceFineClass9C1P0D9Details
open SourceFineClass9C1P0D9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C1P0D9Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 0 9 :=
  (((((fineClass9C1P0D4).join (fineClass9C1P16D4)).join ((fineClass9C1P32D4).join (fineClass9C1P48D4))).join (((fineClass9C1P64D4).join (fineClass9C1P80D4)).join ((fineClass9C1P96D4).join (fineClass9C1P112D4)))).join ((((fineClass9C1P128D4).join (fineClass9C1P144D4)).join ((fineClass9C1P160D4).join (fineClass9C1P176D4))).join (((fineClass9C1P192D4).join (fineClass9C1P208D4)).join ((fineClass9C1P224D4).join (fineClass9C1P240D4))))).join (((((fineClass9C1P256D4).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 1) 272 4 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 1) 288 5 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 1) 320 6 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 1) 384 7 (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C1P0D9 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 1) 0 9 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C2P0D9Details
end SourceFineClass9C2P0D9Details
open SourceFineClass9C2P0D9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C2P0D9Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 0 9 :=
  (((((fineClass9C2P0D4).join (fineClass9C2P16D4)).join ((fineClass9C2P32D4).join (fineClass9C2P48D4))).join (((fineClass9C2P64D4).join (fineClass9C2P80D4)).join ((fineClass9C2P96D4).join (fineClass9C2P112D4)))).join ((((fineClass9C2P128D4).join (fineClass9C2P144D4)).join ((fineClass9C2P160D4).join (fineClass9C2P176D4))).join (((fineClass9C2P192D4).join (fineClass9C2P208D4)).join ((fineClass9C2P224D4).join (fineClass9C2P240D4))))).join (((((fineClass9C2P256D4).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 2) 272 4 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 2) 288 5 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 2) 320 6 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 2) 384 7 (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C2P0D9 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 2) 0 9 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C3P0D9Details
end SourceFineClass9C3P0D9Details
open SourceFineClass9C3P0D9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C3P0D9Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 0 9 :=
  (((((fineClass9C3P0D4).join (fineClass9C3P16D4)).join ((fineClass9C3P32D4).join (fineClass9C3P48D4))).join (((fineClass9C3P64D4).join (fineClass9C3P80D4)).join ((fineClass9C3P96D4).join (fineClass9C3P112D4)))).join ((((fineClass9C3P128D4).join (fineClass9C3P144D4)).join ((fineClass9C3P160D4).join (fineClass9C3P176D4))).join (((fineClass9C3P192D4).join (fineClass9C3P208D4)).join ((fineClass9C3P224D4).join (fineClass9C3P240D4))))).join (((((fineClass9C3P256D4).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 3) 272 4 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 3) 288 5 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 3) 320 6 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 3) 384 7 (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C3P0D9 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 3) 0 9 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C4P0D9Details
end SourceFineClass9C4P0D9Details
open SourceFineClass9C4P0D9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C4P0D9Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 0 9 :=
  (((((fineClass9C4P0D4).join (fineClass9C4P16D4)).join ((fineClass9C4P32D4).join (fineClass9C4P48D4))).join (((fineClass9C4P64D4).join (fineClass9C4P80D4)).join ((fineClass9C4P96D4).join (fineClass9C4P112D4)))).join ((((fineClass9C4P128D4).join (fineClass9C4P144D4)).join ((fineClass9C4P160D4).join (fineClass9C4P176D4))).join (((fineClass9C4P192D4).join (fineClass9C4P208D4)).join ((fineClass9C4P224D4).join (fineClass9C4P240D4))))).join (((((fineClass9C4P256D4).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 4) 272 4 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 4) 288 5 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 4) 320 6 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 4) 384 7 (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C4P0D9 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 4) 0 9 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass9C5P0D9Details
end SourceFineClass9C5P0D9Details
open SourceFineClass9C5P0D9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass9C5P0D9Details.bundle : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 0 9 :=
  (((((fineClass9C5P0D4).join (fineClass9C5P16D4)).join ((fineClass9C5P32D4).join (fineClass9C5P48D4))).join (((fineClass9C5P64D4).join (fineClass9C5P80D4)).join ((fineClass9C5P96D4).join (fineClass9C5P112D4)))).join ((((fineClass9C5P128D4).join (fineClass9C5P144D4)).join ((fineClass9C5P160D4).join (fineClass9C5P176D4))).join (((fineClass9C5P192D4).join (fineClass9C5P208D4)).join ((fineClass9C5P224D4).join (fineClass9C5P240D4))))).join (((((fineClass9C5P256D4).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 5) 272 4 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 5) 288 5 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 5) 320 6 (by decide))).join (FineResidueColumn.empty 9 (PrimePowerAP.Cyclic.res 9 5) 384 7 (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass9C5P0D9 : FineResidueColumn 9 (PrimePowerAP.Cyclic.res 9 5) 0 9 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.ScalarLayers

namespace SourceFineFirstRow9Details
end SourceFineFirstRow9Details
open SourceFineFirstRow9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow9Details.value0 : {n : ℕ // n=trim 26 (span9 1) fineClass9C0P0D9.data} := ⟨trim 26 (span9 1) fineClass9C0P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow9Details.value1 : {n : ℕ // n=trim 26 (span9 1) fineClass9C1P0D9.data} := ⟨trim 26 (span9 1) fineClass9C1P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow9Details.value2 : {n : ℕ // n=trim 26 (span9 1) fineClass9C2P0D9.data} := ⟨trim 26 (span9 1) fineClass9C2P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow9Details.value3 : {n : ℕ // n=trim 26 (span9 1) fineClass9C3P0D9.data} := ⟨trim 26 (span9 1) fineClass9C3P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow9Details.value4 : {n : ℕ // n=trim 26 (span9 1) fineClass9C4P0D9.data} := ⟨trim 26 (span9 1) fineClass9C4P0D9.data, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineFirstRow9Details.value5 : {n : ℕ // n=trim 26 (span9 1) fineClass9C5P0D9.data} := ⟨trim 26 (span9 1) fineClass9C5P0D9.data, rfl⟩

private noncomputable def SourceFineFirstRow9Details.words : ℕ → ℕ
  | 0 => value0.val
  | 1 => value1.val
  | 2 => value2.val
  | 3 => value3.val
  | 4 => value4.val
  | 5 => value5.val
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineFirstRow9 : RefinedRow9 1 where
  data := words
  valid
    | 0,h => by rw [show words 0=_ from value0.property]; exact fineClass9C0P0D9.exact9 h
    | 1,h => by rw [show words 1=_ from value1.property]; exact fineClass9C1P0D9.exact9 h
    | 2,h => by rw [show words 2=_ from value2.property]; exact fineClass9C2P0D9.exact9 h
    | 3,h => by rw [show words 3=_ from value3.property]; exact fineClass9C3P0D9.exact9 h
    | 4,h => by rw [show words 4=_ from value4.property]; exact fineClass9C4P0D9.exact9 h
    | 5,h => by rw [show words 5=_ from value5.property]; exact fineClass9C5P0D9.exact9 h
    | c+6,h => False.elim (by change c+6 < 6 at h; omega)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def row9_1 : GridRow grid9 1 := asGridRow9 fineFirstRow9

end Goldbach.SmallCompositeAP.SortedRows
end

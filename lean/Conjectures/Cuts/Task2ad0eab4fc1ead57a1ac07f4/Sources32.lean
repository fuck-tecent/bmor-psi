import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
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
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources115
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources29

section
namespace Goldbach.SmallCompositeAP

abbrev density15 : ℚ := 44144787456000/(304250263527210*8)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis2Certificate : PLift (∀ i j : Fin 20, expression 2 i.val j.val = coefficient 2 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis2 : ∀ i j : Fin 20, expression 2 i.val j.val = coefficient 2 i.val j.val := basis2Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C0P192D4Details
end SourceFineClass15C0P192D4Details
open SourceFineClass15C0P192D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C0P192D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 192 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P192 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P193 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P194 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P195 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P196 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P197 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P198 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P199 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P200 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P201 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P202 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P203 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P204 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P205 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P206 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P207 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C0P192D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 192 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C0P224D4Details
end SourceFineClass15C0P224D4Details
open SourceFineClass15C0P224D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C0P224D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 224 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P224 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P225 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P226 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P227 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P228 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P229 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P230 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P231 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P232 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P233 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P234 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P235 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P236 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P237 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P238 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P239 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C0P224D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 224 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C0P32D4Details
end SourceFineClass15C0P32D4Details
open SourceFineClass15C0P32D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C0P32D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 32 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P32 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P33 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P34 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P35 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P36 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P37 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P38 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P39 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P40 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P41 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P42 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P43 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P44 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P45 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P46 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P47 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C0P32D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 32 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P0D4Details
end SourceFineClass15C1P0D4Details
open SourceFineClass15C1P0D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P0D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 0 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P0 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P1 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P2 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P3 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P4 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P5 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P6 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P7 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P8 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P9 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P10 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P11 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P12 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P13 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P14 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P15 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P0D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 0 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P160D4Details
end SourceFineClass15C1P160D4Details
open SourceFineClass15C1P160D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P160D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 160 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P160 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P161 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P162 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P163 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P164 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P165 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P166 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P167 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P168 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P169 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P170 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P171 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P172 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P173 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P174 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P175 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P160D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 160 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P176D4Details
end SourceFineClass15C1P176D4Details
open SourceFineClass15C1P176D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P176D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 176 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P176 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P177 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P178 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P179 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P180 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P181 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P182 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P183 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P184 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P185 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P186 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P187 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P188 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P189 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P190 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P191 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P176D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 176 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P224D4Details
end SourceFineClass15C1P224D4Details
open SourceFineClass15C1P224D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P224D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 224 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P224 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P225 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P226 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P227 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P228 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P229 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P230 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P231 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P232 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P233 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P234 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P235 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P236 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P237 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P238 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P239 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P224D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 224 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P256D4Details
end SourceFineClass15C1P256D4Details
open SourceFineClass15C1P256D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P256D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 256 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P256 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P257 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P258 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P259 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P260 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P261 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P262 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P263 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P264 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P265 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P266 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P267 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P268 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P269 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P270 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P271 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P256D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 256 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P64D4Details
end SourceFineClass15C1P64D4Details
open SourceFineClass15C1P64D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P64D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 64 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P64 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P65 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P66 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P67 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P68 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P69 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P70 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P71 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P72 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P73 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P74 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P75 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P76 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P77 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P78 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P79 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P64D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 64 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C2P0D4Details
end SourceFineClass15C2P0D4Details
open SourceFineClass15C2P0D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C2P0D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 0 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P0 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P1 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P2 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P3 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P4 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P5 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P6 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P7 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P8 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P9 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P10 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P11 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P12 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P13 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P14 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P15 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C2P0D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 0 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C3P128D4Details
end SourceFineClass15C3P128D4Details
open SourceFineClass15C3P128D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C3P128D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 128 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P128 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P129 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P130 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P131 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P132 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P133 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P134 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P135 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P136 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P137 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P138 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P139 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P140 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P141 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P142 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P143 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C3P128D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 128 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C3P192D4Details
end SourceFineClass15C3P192D4Details
open SourceFineClass15C3P192D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C3P192D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 192 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P192 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P193 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P194 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P195 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P196 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P197 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P198 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P199 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P200 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P201 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P202 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P203 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P204 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P205 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P206 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P207 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C3P192D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 192 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C4P128D4Details
end SourceFineClass15C4P128D4Details
open SourceFineClass15C4P128D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C4P128D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 128 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P128 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P129 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P130 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P131 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P132 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P133 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P134 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P135 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P136 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P137 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P138 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P139 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P140 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P141 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P142 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P143 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C4P128D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 128 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C5P160D4Details
end SourceFineClass15C5P160D4Details
open SourceFineClass15C5P160D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C5P160D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 160 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P160 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P161 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P162 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P163 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P164 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P165 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P166 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P167 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P168 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P169 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P170 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P171 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P172 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P173 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P174 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P175 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C5P160D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 160 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C5P16D4Details
end SourceFineClass15C5P16D4Details
open SourceFineClass15C5P16D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C5P16D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 16 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P16 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P17 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P18 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P19 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P20 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P21 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P22 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P23 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P24 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P25 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P26 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P27 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P28 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P29 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P30 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P31 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C5P16D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 16 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C5P240D4Details
end SourceFineClass15C5P240D4Details
open SourceFineClass15C5P240D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C5P240D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 240 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P240 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P241 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P242 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P243 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P244 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P245 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P246 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P247 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P248 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P249 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P250 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P251 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P252 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P253 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P254 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P255 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C5P240D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 240 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C6P160D4Details
end SourceFineClass15C6P160D4Details
open SourceFineClass15C6P160D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C6P160D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 6) 160 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P160 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P161 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P162 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P163 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P164 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P165 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P166 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P167 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P168 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P169 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P170 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P171 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P172 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P173 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P174 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P175 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C6P160D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 6) 160 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C6P240D4Details
end SourceFineClass15C6P240D4Details
open SourceFineClass15C6P240D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C6P240D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 6) 240 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P240 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P241 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P242 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P243 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P244 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P245 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P246 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P247 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P248 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P249 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P250 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P251 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P252 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P253 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P254 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P255 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C6P240D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 6) 240 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C7P112D4Details
end SourceFineClass15C7P112D4Details
open SourceFineClass15C7P112D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C7P112D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 112 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P112 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P113 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P114 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P115 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P116 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P117 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P118 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P119 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P120 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P121 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P122 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P123 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P124 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P125 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P126 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P127 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C7P112D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 112 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C7P16D4Details
end SourceFineClass15C7P16D4Details
open SourceFineClass15C7P16D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C7P16D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 16 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P16 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P17 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P18 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P19 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P20 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P21 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P22 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P23 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P24 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P25 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P26 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P27 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P28 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P29 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P30 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P31 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C7P16D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 16 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C7P240D4Details
end SourceFineClass15C7P240D4Details
open SourceFineClass15C7P240D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C7P240D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 240 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P240 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P241 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P242 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P243 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P244 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P245 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P246 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P247 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P248 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P249 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P250 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P251 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P252 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P253 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P254 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P255 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C7P240D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 240 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C7P256D4Details
end SourceFineClass15C7P256D4Details
open SourceFineClass15C7P256D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C7P256D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 256 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P256 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P257 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P258 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P259 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P260 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P261 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P262 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P263 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P264 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P265 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P266 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P267 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P268 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P269 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P270 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P271 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C7P256D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 256 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C7P80D4Details
end SourceFineClass15C7P80D4Details
open SourceFineClass15C7P80D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C7P80D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 80 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P80 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P81 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P82 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P83 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P84 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P85 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P86 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P87 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P88 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P89 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P90 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P91 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P92 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P93 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P94 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P95 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C7P80D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 80 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T6656 : AtomSource grid33 6 6656 :=
  storeProjection grid33 CommonBands.hb13312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T6720 : AtomSource grid33 6 6720 :=
  storeProjection grid33 CommonBands.hb13440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T6784 : AtomSource grid33 6 6784 :=
  storeProjection grid33 CommonBands.hb13568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6784 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T6848 : AtomSource grid33 6 6848 :=
  storeProjection grid33 CommonBands.hb13696k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T6912 : AtomSource grid33 6 6912 :=
  storeProjection grid33 CommonBands.hb13824k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T6976 : AtomSource grid33 6 6976 :=
  storeProjection grid33 CommonBands.hb13952k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T7040 : AtomSource grid33 6 7040 :=
  storeProjection grid33 CommonBands.hb14080k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T7104 : AtomSource grid33 6 7104 :=
  storeProjection grid33 CommonBands.hb14208k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7104 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket15

namespace SourceBucketTable15Details
end SourceBucketTable15Details
open SourceBucketTable15Details

private def SourceBucketTable15Details.counts (a : ℕ) := lane 32 a 0x114be850114be89000000000114be7f00000000000000000114be7e0114be8200000000000000000114be85000000000114be840114be7e00000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0x1f2111e400001f34251360001f4755d380001f5aae8ef0001f6e25b4e0001f81bba580001f956653a0001fa95af7f0001fbd6ffa40001fd1a5c450001fe5f1a490001ffa6a433000200f1be850002023fc12f0002038f3cf2000204e649340002063ee34b0002079845a6000208f33b4700020a53d1d100020bb60cac00020d191b2700020e7dd3df00020fe8806a000211578cea000212c77ca8000214393632000215abd64e0002172308550002189b27d000021a18f10a00021b9b942a00021d2537ed00021eb0e7dc00022040c0a9000221d2b65700022367e223000225016abe0002269d2ad30002283c49ba000229ded5b100022b8609d900022d33361200022ee548240002309da2580002325b24f60002341c9a5e000235e0bba5000237ad12320002397ace6700023b4cc8b500023d23154400023efc4ec9000240d7024c000242b93bb3000244a4ce4d00024691f8d2000248825b2a00024a77a59800024c71f13100024e6ded8d0002506f0db5000252756c8d00025484c74600025699ac97000258b0716b00025acce93a00025cef337100025f1b7a560002614dec9b00026393ba6d000265dbc3ff00026831927200026a8e826800026cf04bc200026f5c0494000271ccd4780002744813cb000276d3a5df00027964d90200027bf8e60c00027e92ba10000281386b15000283e749d80002869c6ac80002895b267c00028c1d24fd00028eefe879000291c61f25000294ae174f000297a4e71900029aa35c1f00029db194600002a0cc0dae0002a3eee9880002a71eaf860002aa5bcbc30002adab61da0002b10960070002b4713f5f0002b7de252a0002bb6510430002befc59560002c2bc3bd80002c68862ad0002ca5ac9f70002ce39f0ba0002d24873550002d67ba83b0002dab6843b0002df01034a0002e363d4820002e7cefed70002ec53f7860002f0f3f3050002f5b03bed0002fa9ed2360002ff97f94a000304b1e956000309e2a90900030f1f1dbd000314739db700031a15b7c70003200ec7d5000326175de700032c3ff7140003327912870003390a325300033fae1ab30003468cf7e600034dab066e000354f5cb8200035c87e80300036467075800036c61331f000374ee4a1c00037d9b5638000386ae1c890003900a0b5d00039a8ed18c0003a57668fe0003b0922e540003bc1c63b80003c7e118e60003d4220a550003e17cf4b40003efcf059c0003fedab62800040f22fa7900041fe0a9470004319e34ab0004451a75a40004593fce8200046fad0122000488f71efc0004a49b7b27000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x4010b9303be340109c67165840107f9f9c04401062da5f9a40104616d59840102954ff7940100c944e73400fefd7a5df400fd31cbd64400fb66396ab400f99ab9e64400f7cf604f1400f60436a58400f43933b11400f26e44431400f0a3b7843400eed93ed30400ed0ed0239400eb4475a4d400e97a625a8400e7b0639d5400e5e66f42a400e41c8f94d400e252f939e400e08997e3d400dec041510400dcf7002be400db2dc9ce8400d964c9b82400d79bd4979400d5d321a13400d40aa68e6400d2427af76400d07a664ba400ceb27ff6a400cceab0ffd400cb2305425400c95b88e9a400c79424711400c5cce4185400c405c8305400c23edd471400c078304f6400beb1b59f3400bceb7a914400bb25730e5400b95f92a79400b799cc73d400b5d455ef6400b40eecdcc400b249ac3e1400b08494891400aebf983fb400acfaa9c35400ab3600e9b400a971ad08f400a7ad678d9400a5e93ed4b400a42541b56400a261708bc400a09dae2b64009eda1852d4009d16af8c04009b5392d404009990a45a840097cdc572d400960b15841400944894fc7400928664ac940090c4652c54008f02fb9364008d41a2f174008b80b173540089bff47f040087ff5adff400863f08d7f400847edafc840082bef67a440080ff824de4007f40344434007d80f965b4007bc1e511d4007a031ef2a4007844946d84007686320d140074c80ca2c4007309fbb6a400714c52adb4006f8ebec154006dd195cdf4006c14c45754006a581f3c2400689bd444940066dfce2984006523f684b40063686585640061ad1c5fe4005ff234c754005e3797cfb4005c7d2d4c64005ac2dc47240059090cab0400574f8ca3f4005596cbf5c40053de438d94005225d787c400506da4c844004eb640bc04004cff7670f4004b48cb9204004992601ed40047dc55b4440046266c0b84004470e645d40042bbc6b7e40041070fbbd4003f530cc3a4003d9f2eb6d4003bebc13934003a38a07284003885a67e540036d2fb492400352144eea400337091e4240031c00b8ec400300fe019d4002e5fe2c374002cb0d37ba4002b01f56dc4002953ae5f440027a60392b40025f8c42aa400244c2ac8240022a03de8d40020f48c1bc4001f4a0deff4001d9fcfebc4001bf6583ef4001a4d69d6640018a680a4940017003702d400155a3f5c740013b4f0750400120ff860b400106bb32f44000ec8eb20c4000d275826c4000b869fdce40009e745584400084865cd840006aa87099400050e47abd40003729bec340001d8cb13d40000410e2f13fffeaadb2ef400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x4010b93041be40109c671b7140107f9fa18b401062da65e240104616db3a40102955049040100c9452c9400fefd7aaf6400fd31cc1d5400fb6639b2c400f99aba1b5400f7cf6084d400f60436d98400f43933e98400f26e447b3400f0a3b7b5b400eed93eff5400ed0ed0588400eb4475d7c400e97a62937400e7b063dc2400e5e66f7b2400e41c8fcd4400e252f95f6400e089981c4400dec0418b2400dcf70065f400db2dca0bf400d964c9fa8400d79bd4cde400d5d321d93400d40aa6bc4400d2427b1e7400d07a66858400ceb28033e400cceab13d4400cb23057a7400c95b8921b400c79424bbf400c5cce4632400c405c8796400c23edd7d6400c07830986400beb1b5eba400bceb7ada4400bb2573575400b95f92f23400b799ccbe7400b5d456369400b40eed113400b249ac746400b08494bf3400aebf987a8400acfaaa06a400ab360133c400a971ad59c400a7ad67e01400a5e93f2c4400a42541fdf400a26170d76400a09dae6b24009eda189434009d16afcf14009b53930e84009990a4a5840097cdc5bc1400960b15c6d40094489548e400928664f2840090c4658494008f02fbe6d4008d41a34134008b80b1c1640089bff4c4e40087ff5b227400863f0916b400847edb34940082bef6b0a40080ff828ff4007f40347f94007d80f99f54007bc1e544c4007a031f23e40078449496540076863232940074c80cc1b4007309fbd3a400714c52db74006f8ebeed64006dd195f4f4006c14c47e34006a581f6ad400689bd471940066dfce5184006523f6ad3400636865ab940061ad1c8604005ff234eb94005e3797fcd4005c7d2d8524005ac2dc76240059090ce56400574f8cdb44005596cc2eb40053de43b454005225d7a57400506da4f184004eb640e344004cff7694d4004b48cbb7940049926056340047dc55ea440046266c4134004470e67ec40042bbc6e0b40041070feea4003f530d0044003d9f2eee54003bebc175b4003a38a0a534003885a6a6140036d2fb6694003521451c34003370920cc40031c00bb2f400300fe03734002e5fe2de64002cb0d3a734002b01f597a4002953ae81740027a603bfc40025f8c4513400244c2ae8940022a03e1b040020f48c5114001f4a0e21f4001d9fd02224001bf65873b4001a4d6a04c40018a680cb0400170037262400155a3f89240013b4f09b6400120ff8856400106bb35234000ec8eb3ea4000d27583d44000b869ff9a40009e745670400084865e1040006aa8722a400050e47ce740003729c0d340001d8cb30340000410e4553fffeaadb3d4400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.counts_at_baseCertificate : PLift (∀ a : Fin 15, a.val.Coprime 15 → counts a.val=wheelStage15.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable15Details.counts_at_base : ∀ a : Fin 15, a.val.Coprime 15 → counts a.val=wheelStage15.count a.val (10^9) := SourceBucketTable15Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density15*fixedSlope (divisorRep i.val) ∧
    density15*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density15 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable15Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density15*fixedSlope (divisorRep i.val) ∧
    density15*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable15Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 1 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 1 (divisorRep i.val) counts density15 ≤ offsetHigh i.val) :=
  ⟨checkOffset 15 1 counts density15 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable15Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 1 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 1 (divisorRep i.val) counts density15 ≤ offsetHigh i.val := SourceBucketTable15Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 2 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 2 (divisorRep i.val) counts density15 ≤ offsetHigh i.val) :=
  ⟨checkOffset 15 2 counts density15 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable15Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 2 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 2 (divisorRep i.val) counts density15 ≤ offsetHigh i.val := SourceBucketTable15Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 4 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 4 (divisorRep i.val) counts density15 ≤ offsetHigh i.val) :=
  ⟨checkOffset 15 4 counts density15 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable15Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 4 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 4 (divisorRep i.val) counts density15 ≤ offsetHigh i.val := SourceBucketTable15Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.bounds7Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 7 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 7 (divisorRep i.val) counts density15 ≤ offsetHigh i.val) :=
  ⟨checkOffset 15 7 counts density15 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable15Details.bounds7 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 7 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 7 (divisorRep i.val) counts density15 ≤ offsetHigh i.val := SourceBucketTable15Details.bounds7Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 8 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 8 (divisorRep i.val) counts density15 ≤ offsetHigh i.val) :=
  ⟨checkOffset 15 8 counts density15 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable15Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 8 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 8 (divisorRep i.val) counts density15 ≤ offsetHigh i.val := SourceBucketTable15Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.bounds11Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 11 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 11 (divisorRep i.val) counts density15 ≤ offsetHigh i.val) :=
  ⟨checkOffset 15 11 counts density15 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable15Details.bounds11 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 11 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 11 (divisorRep i.val) counts density15 ≤ offsetHigh i.val := SourceBucketTable15Details.bounds11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.bounds13Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 13 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 13 (divisorRep i.val) counts density15 ≤ offsetHigh i.val) :=
  ⟨checkOffset 15 13 counts density15 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable15Details.bounds13 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 13 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 13 (divisorRep i.val) counts density15 ≤ offsetHigh i.val := SourceBucketTable15Details.bounds13Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable15Details.bounds14Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 14 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 14 (divisorRep i.val) counts density15 ≤ offsetHigh i.val) :=
  ⟨checkOffset 15 14 counts density15 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable15Details.bounds14 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 15 14 (divisorRep i.val) counts density15 ∧
    storedOffset true 15 14 (divisorRep i.val) counts density15 ≤ offsetHigh i.val := SourceBucketTable15Details.bounds14Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 15) (hc : a.Coprime 15) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density15*fixedSlope b ∧ density15*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 15 a b wheelStage15.count density15 ∧
    fixedOffset true 15 a b wheelStage15.count density15 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 15, r.val.Coprime 15 → offsetLow i.val ≤ storedOffset false 15 r.val (divisorRep i.val) counts density15 ∧
      storedOffset true 15 r.val (divisorRep i.val) counts density15 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 15) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 3 15) h)
    · exact bounds4 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 5 15) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 6 15) h)
    · exact bounds7 i
    · exact bounds8 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 9 15) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 10 15) h)
    · exact bounds11 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 12 15) h)
    · exact bounds13 i
    · exact bounds14 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 15 a (divisorRep i.val) counts density15=fixedOffset u 15 a b wheelStage15.count density15 := by
    rw [← storedOffset_rep u 15 a b counts density15 hb]
    exact storedOffset_eq u density15 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket15

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceUniformTable15Details
end SourceUniformTable15Details
open SourceUniformTable15Details

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceUniformTable15Details.uniformBounds15 : UniformTable 15 wheelStage15.count density15 177 :=
  UniformTable.ofBounds Bucket15.coefficient Bucket15.offsetLow Bucket15.offsetHigh
    Bucket15.lookup (by decide +kernel) (by decide +kernel)

def uniformTable15 : UniformTable 15 wheelStage15.count density15 177 where
  slope := rawSlope Bucket15.coefficient
  low k := ⌊Bucket15.offsetLow k⌋
  high k := ⌈Bucket15.offsetHigh k⌉
  lookup := uniformBounds15.lookup
  leading := uniformBounds15.leading

theorem uniform_density15 : Density.ErrorBound 15 LogShort.wheel (density15:ℝ) ((57161152/323323:ℚ):ℝ) := by
  convert wheel_density15 using 2 <;> norm_num [density15]

end Goldbach.SmallCompositeAP
end

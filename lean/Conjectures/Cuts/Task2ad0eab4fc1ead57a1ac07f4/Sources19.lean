import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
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
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources115
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources124
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources17
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources43

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.NodeMoments

namespace SourceEarlyFineSeventhDetails
end SourceEarlyFineSeventhDetails
open SourceEarlyFineSeventhDetails

private noncomputable def SourceEarlyFineSeventhDetails.earlyRangeCertificate : PLift (∀ (p : Fin 4) (u : Bool),
    (¬ 7*atomBase9+delta u 7 ≤ refinedLayout9.firstBin p 0+1) ∧
    refinedLayout9.firstBin p 0+4*refinedLayout9.length p 0+1 ≤ 7*atomBase9) :=
  ⟨by
  decide +kernel⟩

private theorem SourceEarlyFineSeventhDetails.earlyRange : ∀ (p : Fin 4) (u : Bool),
    (¬ 7*atomBase9+delta u 7 ≤ refinedLayout9.firstBin p 0+1) ∧
    refinedLayout9.firstBin p 0+4*refinedLayout9.length p 0+1 ≤ 7*atomBase9 := SourceEarlyFineSeventhDetails.earlyRangeCertificate.down

theorem earlySeventh9 (row : RefinedRow9 7) (c : Fin 6) (p : Fin 4) (u : Bool) :
    binSample9 row c p 0 u=0 := by
  simp only [binSample9, refinedSampleWord9, ite_eq_right (earlyRange p u).1,
    ite_eq_left (earlyRange p u).2]

def earlyFineMoment9 (row : RefinedRow9 7) (c : Fin 6) (p : Fin 4) (u : Bool) :
    {v : ℕ // v = binSample9 row c p 0 u} := ⟨0, (earlySeventh9 row c p u).symm⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C0P16D4Details
end SourceFineClass15C0P16D4Details
open SourceFineClass15C0P16D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C0P16D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 16 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P16 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P17 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P18 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P19 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P20 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P21 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P22 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P23 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P24 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P25 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P26 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P27 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P28 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P29 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P30 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P31 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C0P16D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 16 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P48D4Details
end SourceFineClass15C1P48D4Details
open SourceFineClass15C1P48D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P48D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 48 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P48 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P49 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P50 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P51 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P52 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P53 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P54 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P55 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P56 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P57 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P58 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P59 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P60 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P61 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P62 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P63 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P48D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 48 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C3P224D4Details
end SourceFineClass15C3P224D4Details
open SourceFineClass15C3P224D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C3P224D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 224 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P224 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P225 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P226 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P227 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P228 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P229 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P230 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P231 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P232 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P233 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P234 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P235 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P236 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P237 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P238 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P239 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C3P224D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 224 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C4P144D4Details
end SourceFineClass15C4P144D4Details
open SourceFineClass15C4P144D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C4P144D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 144 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P144 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P145 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P146 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P147 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P148 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P149 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P150 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P151 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P152 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P153 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P154 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P155 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P156 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P157 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P158 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P159 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C4P144D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 144 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C5P224D4Details
end SourceFineClass15C5P224D4Details
open SourceFineClass15C5P224D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C5P224D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 224 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P224 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P225 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P226 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P227 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P228 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P229 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P230 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P231 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P232 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P233 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P234 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P235 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P236 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P237 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P238 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P239 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C5P224D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 224 4 := by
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
noncomputable def published33T5120 : AtomSource grid33 6 5120 :=
  storeProjection grid33 CommonBands.hb10240k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T5184 : AtomSource grid33 6 5184 :=
  storeProjection grid33 CommonBands.hb10368k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T5248 : AtomSource grid33 6 5248 :=
  storeProjection grid33 CommonBands.hb10496k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T5312 : AtomSource grid33 6 5312 :=
  storeProjection grid33 CommonBands.hb10624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T5376 : AtomSource grid33 6 5376 :=
  storeProjection grid33 CommonBands.hb10752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T5440 : AtomSource grid33 6 5440 :=
  storeProjection grid33 CommonBands.hb10880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T5504 : AtomSource grid33 6 5504 :=
  storeProjection grid33 CommonBands.hb11008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T5568 : AtomSource grid33 6 5568 :=
  storeProjection grid33 CommonBands.hb11136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5568 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10752 : AtomSource grid33 6 10752 :=
  storeProjection grid33 CommonBands.hb21504k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10816 : AtomSource grid33 6 10816 :=
  storeProjection grid33 CommonBands.hb21632k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10880 : AtomSource grid33 6 10880 :=
  storeProjection grid33 CommonBands.hb21760k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10944 : AtomSource grid33 6 10944 :=
  storeProjection grid33 CommonBands.hb21888k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11008 : AtomSource grid33 6 11008 :=
  storeProjection grid33 CommonBands.hb22016k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11072 : AtomSource grid33 6 11072 :=
  storeProjection grid33 CommonBands.hb22144k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11136 : AtomSource grid33 6 11136 :=
  storeProjection grid33 CommonBands.hb22272k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11200 : AtomSource grid33 6 11200 :=
  storeProjection grid33 CommonBands.hb22400k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11200 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11776 : AtomSource grid33 6 11776 :=
  storeProjection grid33 CommonBands.hb23552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11840 : AtomSource grid33 6 11840 :=
  storeProjection grid33 CommonBands.hb23680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11904 : AtomSource grid33 6 11904 :=
  storeProjection grid33 CommonBands.hb23808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11968 : AtomSource grid33 6 11968 :=
  storeProjection grid33 CommonBands.hb23936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12032 : AtomSource grid33 6 12032 :=
  storeProjection grid33 CommonBands.hb24064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12096 : AtomSource grid33 6 12096 :=
  storeProjection grid33 CommonBands.hb24192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12160 : AtomSource grid33 6 12160 :=
  storeProjection grid33 CommonBands.hb24320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12224 : AtomSource grid33 6 12224 :=
  storeProjection grid33 CommonBands.hb24448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2560 : AtomSource grid33 6 2560 :=
  storeProjection grid33 CommonBands.hb5120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2624 : AtomSource grid33 6 2624 :=
  storeProjection grid33 CommonBands.hb5248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2688 : AtomSource grid33 6 2688 :=
  storeProjection grid33 CommonBands.hb5376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2688 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2752 : AtomSource grid33 6 2752 :=
  storeProjection grid33 CommonBands.hb5504k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2816 : AtomSource grid33 6 2816 :=
  storeProjection grid33 CommonBands.hb5632k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2880 : AtomSource grid33 6 2880 :=
  storeProjection grid33 CommonBands.hb5760k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2944 : AtomSource grid33 6 2944 :=
  storeProjection grid33 CommonBands.hb5888k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T3008 : AtomSource grid33 6 3008 :=
  storeProjection grid33 CommonBands.hb6016k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3008 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7680 : AtomSource grid51 6 7680 :=
  storeProjection grid51 CommonBands.hb15360k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7744 : AtomSource grid51 6 7744 :=
  storeProjection grid51 CommonBands.hb15488k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7744 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7808 : AtomSource grid51 6 7808 :=
  storeProjection grid51 CommonBands.hb15616k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7872 : AtomSource grid51 6 7872 :=
  storeProjection grid51 CommonBands.hb15744k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7936 : AtomSource grid51 6 7936 :=
  storeProjection grid51 CommonBands.hb15872k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8000 : AtomSource grid51 6 8000 :=
  storeProjection grid51 CommonBands.hb16000k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8000 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8064 : AtomSource grid51 6 8064 :=
  storeProjection grid51 CommonBands.hb16128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8128 : AtomSource grid51 6 8128 :=
  storeProjection grid51 CommonBands.hb16256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8128 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16464 : AtomSource grid51 4 16464 :=
  storeProjection grid51 CommonBands.hb32928k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16480 : AtomSource grid51 4 16480 :=
  storeProjection grid51 CommonBands.hb32960k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16496 : AtomSource grid51 4 16496 :=
  storeProjection grid51 CommonBands.hb32992k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16512 : AtomSource grid51 4 16512 :=
  storeProjection grid51 CommonBands.hb33024k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16528 : AtomSource grid51 4 16528 :=
  storeProjection grid51 CommonBands.hb33056k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16544 : AtomSource grid51 4 16544 :=
  storeProjection grid51 CommonBands.hb33088k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16560 : AtomSource grid51 4 16560 :=
  storeProjection grid51 CommonBands.hb33120k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16576 : AtomSource grid51 4 16576 :=
  storeProjection grid51 CommonBands.hb33152k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16576 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry9P1S0 : regionSpec9.fullGeometry 1 0 :=
  geo1048576_1_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry9P1S2 : regionSpec9.fullGeometry 1 2 :=
  geo1048576_1_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry9P2S0 : regionSpec9.fullGeometry 2 0 :=
  geo1048576_2_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry9P3S2 : regionSpec9.fullGeometry 3 2 :=
  geo1048576_3_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density45Certificate : PLift (ErrorBound 45 LogShort.wheel (796262400/131710070791) (88200160/323323)) :=
  ⟨by
  have origin : ShiftLimits 45 646646 207360 3365212 3572572 248062950 488577 (prefixStage646646.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage646646 profile646646 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density45 : ErrorBound 45 LogShort.wheel (796262400/131710070791) (88200160/323323) := wheel_density45Certificate.down

end Goldbach.SmallCompositeAP
end

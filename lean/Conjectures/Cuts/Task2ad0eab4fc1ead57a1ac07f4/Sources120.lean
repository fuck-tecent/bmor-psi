import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources102
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources103
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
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
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources12
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources17
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources43

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis0Certificate : PLift (∀ i j : Fin 12, expression 0 i.val j.val = coefficient 0 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis0 : ∀ i j : Fin 12, expression 0 i.val j.val = coefficient 0 i.val j.val := basis0Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis10Certificate : PLift (∀ i j : Fin 12, expression 10 i.val j.val = coefficient 10 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis10 : ∀ i j : Fin 12, expression 10 i.val j.val = coefficient 10 i.val j.val := basis10Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis11Certificate : PLift (∀ i j : Fin 12, expression 11 i.val j.val = coefficient 11 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis11 : ∀ i j : Fin 12, expression 11 i.val j.val = coefficient 11 i.val j.val := basis11Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis2Certificate : PLift (∀ i j : Fin 12, expression 2 i.val j.val = coefficient 2 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis2 : ∀ i j : Fin 12, expression 2 i.val j.val = coefficient 2 i.val j.val := basis2Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis8Certificate : PLift (∀ i j : Fin 12, expression 8 i.val j.val = coefficient 8 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis8 : ∀ i j : Fin 12, expression 8 i.val j.val = coefficient 8 i.val j.val := basis8Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis9Certificate : PLift (∀ i j : Fin 12, expression 9 i.val j.val = coefficient 9 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis9 : ∀ i j : Fin 12, expression 9 i.val j.val = coefficient 9 i.val j.val := basis9Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint9D2 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic9.plan (26*gridSpan grid9 2) t row9_1.data row9_1.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P192D4Details
end SourceFineClass15C1P192D4Details
open SourceFineClass15C1P192D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P192D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 192 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P192 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P193 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P194 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P195 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P196 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P197 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P198 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P199 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P200 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P201 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P202 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P203 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P204 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P205 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P206 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P207 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P192D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 192 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C2P48D4Details
end SourceFineClass15C2P48D4Details
open SourceFineClass15C2P48D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C2P48D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 48 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P48 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P49 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P50 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P51 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P52 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P53 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P54 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P55 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P56 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P57 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P58 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P59 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P60 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P61 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P62 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P63 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C2P48D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 48 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def fineAllowance9 (k : ℕ) : ℕ := 245+62*(k-1)+184*min (k-1) 28
def fineSlope9 (k : ℕ) : ℕ := ⌊Bucket9.coefficient k*2^40⌋₊
def fineOffset9 (upper : Bool) (k : ℕ) : ℤ :=
  if upper then ⌈Bucket9.offsetHigh k⌉+1 else ⌊Bucket9.offsetLow k⌋-1

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T10240 : AtomSource grid21 7 10240 :=
  storeProjection grid21 CommonBands.b10240k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T10368 : AtomSource grid21 7 10368 :=
  storeProjection grid21 CommonBands.b10368k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T10496 : AtomSource grid21 7 10496 :=
  storeProjection grid21 CommonBands.b10496k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T10624 : AtomSource grid21 7 10624 :=
  storeProjection grid21 CommonBands.b10624k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T10752 : AtomSource grid21 7 10752 :=
  storeProjection grid21 CommonBands.b10752k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T10880 : AtomSource grid21 7 10880 :=
  storeProjection grid21 CommonBands.b10880k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T11008 : AtomSource grid21 7 11008 :=
  storeProjection grid21 CommonBands.b11008k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T11136 : AtomSource grid21 7 11136 :=
  storeProjection grid21 CommonBands.b11136k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T11264 : AtomSource grid21 7 11264 :=
  storeProjection grid21 CommonBands.b11264k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T11392 : AtomSource grid21 7 11392 :=
  storeProjection grid21 CommonBands.b11392k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T11520 : AtomSource grid21 7 11520 :=
  storeProjection grid21 CommonBands.b11520k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T11648 : AtomSource grid21 7 11648 :=
  storeProjection grid21 CommonBands.b11648k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T11776 : AtomSource grid21 7 11776 :=
  storeProjection grid21 CommonBands.b11776k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T11904 : AtomSource grid21 7 11904 :=
  storeProjection grid21 CommonBands.b11904k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T12032 : AtomSource grid21 7 12032 :=
  storeProjection grid21 CommonBands.b12032k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T12160 : AtomSource grid21 7 12160 :=
  storeProjection grid21 CommonBands.b12160k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T13312 : AtomSource grid21 7 13312 :=
  storeProjection grid21 CommonBands.b13312k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T13440 : AtomSource grid21 7 13440 :=
  storeProjection grid21 CommonBands.b13440k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T13568 : AtomSource grid21 7 13568 :=
  storeProjection grid21 CommonBands.b13568k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T13696 : AtomSource grid21 7 13696 :=
  storeProjection grid21 CommonBands.b13696k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T13824 : AtomSource grid21 7 13824 :=
  storeProjection grid21 CommonBands.b13824k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T13952 : AtomSource grid21 7 13952 :=
  storeProjection grid21 CommonBands.b13952k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T14080 : AtomSource grid21 7 14080 :=
  storeProjection grid21 CommonBands.b14080k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T14208 : AtomSource grid21 7 14208 :=
  storeProjection grid21 CommonBands.b14208k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T2048 : AtomSource grid21 7 2048 :=
  storeProjection grid21 CommonBands.b2048k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T2176 : AtomSource grid21 7 2176 :=
  storeProjection grid21 CommonBands.b2176k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T2304 : AtomSource grid21 7 2304 :=
  storeProjection grid21 CommonBands.b2304k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T2432 : AtomSource grid21 7 2432 :=
  storeProjection grid21 CommonBands.b2432k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T2560 : AtomSource grid21 7 2560 :=
  storeProjection grid21 CommonBands.b2560k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T2688 : AtomSource grid21 7 2688 :=
  storeProjection grid21 CommonBands.b2688k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T2816 : AtomSource grid21 7 2816 :=
  storeProjection grid21 CommonBands.b2816k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T2944 : AtomSource grid21 7 2944 :=
  storeProjection grid21 CommonBands.b2944k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T24576 : AtomSource grid21 7 24576 :=
  storeProjection grid21 CommonBands.b24576k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T24704 : AtomSource grid21 7 24704 :=
  storeProjection grid21 CommonBands.b24704k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T24832 : AtomSource grid21 7 24832 :=
  storeProjection grid21 CommonBands.b24832k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T24960 : AtomSource grid21 7 24960 :=
  storeProjection grid21 CommonBands.b24960k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T25088 : AtomSource grid21 7 25088 :=
  storeProjection grid21 CommonBands.b25088k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T25216 : AtomSource grid21 7 25216 :=
  storeProjection grid21 CommonBands.b25216k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T25344 : AtomSource grid21 7 25344 :=
  storeProjection grid21 CommonBands.b25344k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T25472 : AtomSource grid21 7 25472 :=
  storeProjection grid21 CommonBands.b25472k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T25600 : AtomSource grid21 7 25600 :=
  storeProjection grid21 CommonBands.b25600k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T25728 : AtomSource grid21 7 25728 :=
  storeProjection grid21 CommonBands.b25728k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T25856 : AtomSource grid21 7 25856 :=
  storeProjection grid21 CommonBands.b25856k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T25984 : AtomSource grid21 7 25984 :=
  storeProjection grid21 CommonBands.b25984k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T26112 : AtomSource grid21 7 26112 :=
  storeProjection grid21 CommonBands.b26112k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T26240 : AtomSource grid21 7 26240 :=
  storeProjection grid21 CommonBands.b26240k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T26368 : AtomSource grid21 7 26368 :=
  storeProjection grid21 CommonBands.b26368k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T26496 : AtomSource grid21 7 26496 :=
  storeProjection grid21 CommonBands.b26496k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T27648 : AtomSource grid21 7 27648 :=
  storeProjection grid21 CommonBands.b27648k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T27776 : AtomSource grid21 7 27776 :=
  storeProjection grid21 CommonBands.b27776k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T27904 : AtomSource grid21 7 27904 :=
  storeProjection grid21 CommonBands.b27904k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T28032 : AtomSource grid21 7 28032 :=
  storeProjection grid21 CommonBands.b28032k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T28160 : AtomSource grid21 7 28160 :=
  storeProjection grid21 CommonBands.b28160k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T28288 : AtomSource grid21 7 28288 :=
  storeProjection grid21 CommonBands.b28288k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T28416 : AtomSource grid21 7 28416 :=
  storeProjection grid21 CommonBands.b28416k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T28544 : AtomSource grid21 7 28544 :=
  storeProjection grid21 CommonBands.b28544k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T4096 : AtomSource grid21 7 4096 :=
  storeProjection grid21 CommonBands.b4096k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T4224 : AtomSource grid21 7 4224 :=
  storeProjection grid21 CommonBands.b4224k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T4352 : AtomSource grid21 7 4352 :=
  storeProjection grid21 CommonBands.b4352k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T4480 : AtomSource grid21 7 4480 :=
  storeProjection grid21 CommonBands.b4480k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T4608 : AtomSource grid21 7 4608 :=
  storeProjection grid21 CommonBands.b4608k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T4736 : AtomSource grid21 7 4736 :=
  storeProjection grid21 CommonBands.b4736k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T4864 : AtomSource grid21 7 4864 :=
  storeProjection grid21 CommonBands.b4864k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T4992 : AtomSource grid21 7 4992 :=
  storeProjection grid21 CommonBands.b4992k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T4096 : AtomSource grid51 6 4096 :=
  storeProjection grid51 CommonBands.hb8192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T4160 : AtomSource grid51 6 4160 :=
  storeProjection grid51 CommonBands.hb8320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T4224 : AtomSource grid51 6 4224 :=
  storeProjection grid51 CommonBands.hb8448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T4288 : AtomSource grid51 6 4288 :=
  storeProjection grid51 CommonBands.hb8576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T4352 : AtomSource grid51 6 4352 :=
  storeProjection grid51 CommonBands.hb8704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T4416 : AtomSource grid51 6 4416 :=
  storeProjection grid51 CommonBands.hb8832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T4480 : AtomSource grid51 6 4480 :=
  storeProjection grid51 CommonBands.hb8960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T4544 : AtomSource grid51 6 4544 :=
  storeProjection grid51 CommonBands.hb9088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4544 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry21P1S0 : regionSpec21.fullGeometry 1 0 :=
  geo524288_1_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D2T0 := savedNatural (cyclotomicPoint9D2 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D2T1 := savedNatural (cyclotomicPoint9D2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D2T2 := savedNatural (cyclotomicPoint9D2 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D2T3 := savedNatural (cyclotomicPoint9D2 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D2T4 := savedNatural (cyclotomicPoint9D2 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D2T5 := savedNatural (cyclotomicPoint9D2 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D2T6 := savedNatural (cyclotomicPoint9D2 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D2T7 := savedNatural (cyclotomicPoint9D2 7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def parameters9 : IntegerParameters := ⟨0x40164c4056dd40164c4051cd3aa000029816d300401625decf81401625dec9b13a62000299adc19e4015ff7f81b24015ff7f7b053a2400029b4726f64015d923316f4015d9232b8339e600029ce3e13f4015b2c9240c4015b2c91d6039a800029e83246840158c715b4640158c715577396a0002a024f8754015661b18fa4015661b13ed392c0002a1c886f840153fca37bc40153fca338c38ee0002a3723f544015197babda4015197ba86b38b00002a51eaa314014f32f78e74014f32f74b838720002a6cdd05c4014cce4d7eb4014cce4d2e038340002a87ecdb64014a69d60cb4014a69d5c8237f60002aa33859a40148059e84540148059e2f537b80002abecfe0640145a19a97b40145a19a40b377a0002adaa56e9401433db0abe401433db04ef373c0002af69a69840140da4a65340140da49ffb36fe0002b1330c464013e76fec6c4013e76fe5ac36c00002b2fe84644013c13c07dd4013c13c01f936820002b4cb078840139b09d1dd40139b09cc9136440002b699a45f401374dd8bd0401374dd86d736060002b86fc26d40134eb2fcd440134eb2f86435c80002ba4810e5401328894a234013288945e5358a0002bc21798a401302615100401302614d77354c0002bdfd1a7e4012dc3f73724012dc3f6f15350e0002bfe0ab384012b62203374012b621fde534d00002c1ca113840129005766840129005719f34920002c3b4a635401269eab3b4401269eaaf2134540002c5a19d98401243d0d743401243d0d1d734160002c78fc86940121dbb80ac40121dbb7a4a33d80002c9840b1c4011f7a712934011f7a70cba339a0002cb798a6b4011d19827644011d198224b335c0002cd7696b94011ab8de5c74011ab8de077331e0002cf7a1ae34011858a43944011858a3f0432e00002d186f53c40115f888b8f40115f88862532a20002d3968a7a4011398aaf434011398aa9fa32640002d5abab8c4011138ec5584011138ebf8632260002d7c39dca4010ed95ca954010ed95c40431e80002d9dfd82f4010c7a0c4384010c7a0bd0431aa0002dc01e3a94010a1adbb904010a1adb3d3316c0002de26e3c440107bbdb47140107bbdabf6312e0002e050624d401055d0b4fc401055d0adc930f00002e27e724240102fe7cb4a40102fe7c50e30b20002e4b2b7cc40100a040c1540100a04072130740002e6eef2c3400fe4247d55400fe424795630360002e931b586400fbe4a3bba400fbe4a38112ff80002eb7cd876400f987446e1400f987442e12fba0002edcedbf3400f72a19329400f72a18fcd2f7c0002f0262328400f4cd10eeb400f4cd10bcd2f3e0002f280fa31400f27072ea4400f27072b412f000002f4e6c2ee400f013e6cc7400f013e68c72ec20002f74e6889400edb7909c2400edb79069c2e840002f9bbb647400eb5b70f92400eb5b70cbc2e460002fc2ec705400e8ff75fd0400e8ff75bcc2e080002fea5be62400e6a38d55a400e6a38d15d2dca0003011eadbb400e44801927400e4480146b2d8c000303a1a4ee400e1ece71b9400e1ece6dbc2d4e000306311312400df91dfb77400df91df8542d10000308c2a119400dd36fed14400dd36fe9342cd200030b58798d400dadc57f33400dadc57a7b2c9400030df4dccb400d881ebb60400d881eb7662c5600031097ec42400d6279323c400d62792ec52c180003133d3cbc400d3cd760fe400d3cd75dbe2bda000315e9679c400d17394f86400d17394c672b9c0003189c90bd400cf1a1963a400cf1a1925f2b5e00031b5bb45e400ccc0db7b7400ccc0db3052b2000031e223b74400ca67b2513400ca67b1fa52ae2000320eb41e4400c80ec7a9d400c80ec75f52aa4000323bbe1a2400c5b61c4d6400c5b61c1022a66000326944497400c35ddbe3f400c35ddbb292a2800032979f873400c105dca7a400c105dc6a829ea00032c67e624400beaea5318400beaea4e4429ac00032f6fa33c400bc57844e6400bc578402d296e0003327a5aaa400ba00ecf4e400ba00ecaee2930000335976dee400b7aa9ba33400b7aa9b61d28f2000338be0335400b554797b1400b554793e428b400033beb0fae400b2feb6c23400b2feb67a9287600033f255b71400b0a924553400b0a923f9728380003426670a1400ae53f3ab7400ae53f359c27fa000345b56fb9400abff58c6b400abff5879c27bc0003491a327f400a9aaf0ae9400a9aaf05e6277e00034c8676ad400a756a2276400a756a1d52274000034ff68810400a502870e1400a50286cae27020003536e4d6a400a2aed43c0400a2aed3ed226c4000356f5e41d400a05b70df4400a05b70880268600035a89b7cb4009e084303a4009e0842bb8264800035e25e3b64009bb5667674009bb566245260a000361ceddfb4009962a532b4009962a4d4e25cc0003657c315140097106e83e40097106e352258e0003693fe0a240094be53e9e40094be53af4255000036d082987400926cc7fa1400926cc7ba72512000370e81f14400901bb0a35400901bb071024d4000374dbdecc4008dcad48654008dcad44582496000378d9d02a4008b7a709c14008b7a705e3245800037cecc5d6400892a68739400892a682e5241a00038110123e40086da9e4ab40086da9df1823dc0003853e8cb5400848b324ff400848b31ff2239e0003897e3f5d400823c26073400823c25c20236000038dcfba594007fed9be584007fed9ba4d232200039239d7ce4007d9f755074007d9f7512d22e4000396b72ab44007b5191f7d4007b5191bde22a600039b41a9d44007903d08ce4007903d0537226800039fd2dc3940076b6bbc9a40076b6bb988222a0003a486c059400746a110fb400746a10e4d21ec0003a950771d400721e65863400721e6561f21ae0003ae504fca4006fd304ecf4006fd304cc021700003b36083924006d87ca3004006d87ca0b321320003b8790d4a4006b3cdbe1e4006b3cdbaf620f40003bda2964d40068f3012d940068f300ec420b60003c30b447140066a9f371e40066a9f338e20780003c8a4e04f40064610f96e40064610f646203a0003ce48b04e4006218806214006218803091ffc0003d40159b84005fd07275c4005fd0723721fbe0003d9da70ae4005d88903864005d88900661f800003dfbea91f4005b41333854005b41330c81f420003e5c54a0840058fa5e7a840058fa5e43b1f040003ebefeeb240056b41529840056b414f791ec60003f2404fe7400546ebbe0b400546ebbb111e880003f8d3c2f3400522993d554005229939a41e4a0003ff754c634004fe501d624004fe501a3a1e0c000406428c734004da0d61784004da0d5ef81dce00040d2e36b74004b5cde26c4004b5cde0891d90000414297cfc40049194f2e840049194f0c21d5200041b44d24a40046d706bf640046d706a801d14000422c79fb4400449618062400449617e221cd600042abe5fc7400425564e9c400425564cba1c98000432c9d28940040152af8f40040152ad7a1c5a00043afff41b4003dd52e7304003dd52e5cf1c1c0004434c18b54003b966f7f34003b966f5c41bde00044c0d986f4003957f21984003957f1f711ae8000454e8239a400371a3e05a400371a3ddb119f200045e114a8840034dd5a47a40034dd5a2c018fc0004678eb33e40032a105ba240032a1058c6180600047147ba0240030658e90c40030658e644171000047b5fe0044002e2afd70b4002e2afd4de161a000485deb4754002bf0bb0ee4002bf0bae61152400049081997f40029b812d2340029b812a4b142e00049be862d0400277fc027c400277fbff5813380004a779c84b400254875ec8400254875b0b12420004b392d0b64002311e2c2b4002311e27ee114c0004c00d647c40020de012d840020de00e0310560004ce13c2114001eaaf45ba4001eaaf401c0f600004dc9de1524001c7854d424001c78547f10e6a0004eb6d931b4001a46963fb4001a4695edb0d740004fad084f540018154b70e40018154b1a30c7e00050a81768840015e4ef28240015e4eee470b8800051ad80dc740013b68f13c40013b68ede40a9200052ca69b9b4001189cb14e4001189cadab099c00053fbeb2264000f5e2aa544000f5e2a7df08a6000553ce48364000d345c9ef4000d345c6d007b000056983f8a24000b0b328f74000b0b3262406ba00057fd6370a40008e35edca40008e35eb0d05c40005977d9b8f40006bdb50b440006bdb4e9604ce0005b1789cda4000498d01144000498cfe8d03d80005cc5513584000276643ab40002766417002e20005ea3c01824000056bdba04000056bd9f301ec00060bf429513fffe39245233fffe39243fe00f6000630cf4edf4000000000013fffffffffff00f6000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def parameters9_correctCertificate : PLift (parameters9.Agrees fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem parameters9_correct : parameters9.Agrees fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 := parameters9_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples9D2 : ℕ → ℕ
  | 0 => cyclotomicValue9D2T0.val
  | 1 => cyclotomicValue9D2T1.val
  | 2 => cyclotomicValue9D2T2.val
  | 3 => cyclotomicValue9D2T3.val
  | 4 => cyclotomicValue9D2T4.val
  | 5 => cyclotomicValue9D2T5.val
  | 6 => cyclotomicValue9D2T6.val
  | 7 => cyclotomicValue9D2T7.val
  | _ => 0

private theorem storedPoints9D2 : ∀ t : Fin 8, cyclotomicSamples9D2 t.val = cyclotomicPoint9D2 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue9D2T0.property
    | ⟨1, _⟩ => cyclotomicValue9D2T1.property
    | ⟨2, _⟩ => cyclotomicValue9D2T2.property
    | ⟨3, _⟩ => cyclotomicValue9D2T3.property
    | ⟨4, _⟩ => cyclotomicValue9D2T4.property
    | ⟨5, _⟩ => cyclotomicValue9D2T5.property
    | ⟨6, _⟩ => cyclotomicValue9D2T6.property
    | ⟨7, _⟩ => cyclotomicValue9D2T7.property
    | ⟨k+8, hk⟩ => False.elim (by change k+8 < 8 at hk; omega)

noncomputable def cyclotomicProduct9D2 : GridRow grid9 2 :=
  GroupProduct.signedRow (grid:=grid9) (a:=1) (b:=1) Cyclotomic9.plan row9_1 row9_1 true (fun _ => rfl) cyclotomicSamples9D2 (fun t ht => storedPoints9D2 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D2C0 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 2) 0 cyclotomicSamples9D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D2C1 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 2) 1 cyclotomicSamples9D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D2C2 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 2) 2 cyclotomicSamples9D2)

end Goldbach.SmallCompositeAP.SortedRows
end

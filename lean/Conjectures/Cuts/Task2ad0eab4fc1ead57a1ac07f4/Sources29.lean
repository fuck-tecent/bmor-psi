import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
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
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources115
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources118
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources120
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources43

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis14Certificate : PLift (∀ i j : Fin 18, expression 14 i.val j.val = coefficient 14 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis14 : ∀ i j : Fin 18, expression 14 i.val j.val = coefficient 14 i.val j.val := basis14Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D2C3 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 2) 3 cyclotomicSamples9D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D2C4 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 2) 4 cyclotomicSamples9D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn9D2C5 := savedNatural (GroupProduct.signedResult Cyclotomic9.plan (26*gridSpan grid9 2) 5 cyclotomicSamples9D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def discrepancyPrimes9 : List ℕ := [2,5,7,11,13,17,19,23,29,31,37,41]

def discrepancyOffset9 := progressionOffset 101416754509070 78879697951499

noncomputable def discrepancyCheck9 (a p : ℕ) :=
  bandPageOk 9 a (discrepancyOffset9 a) 12 28665446400 131710070791 47 p discrepancyPrimes9 fastRank9

theorem discrepancy9_from_pages
    (checks : ∀ a < 9, a.Coprime 9 → ∀ p < 9858, discrepancyCheck9 a p = true) :
    RankBand 9 (10^12/43) fastRank9 rho9 61 := by
  have shift : ∀ a : Fin 9, 9*(discrepancyOffset9 a.val+1) ≡ a.val [MOD discrepancyPrimes9.prod] := by
    decide +kernel
  exact rankBand_of_pages (ps:=discrepancyPrimes9) (k:=12) (pages:=9858) (num:=28665446400)
    (den:=131710070791) (err:=47) fastRank9_correct (by decide) (by decide)
    (fun a ha => shift ⟨a,ha⟩) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) checks

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

abbrev error9 : ℚ := 78969952/323323

theorem sample_density9 : Density.ErrorBound 9 LogShort.wheel (rho9:ℝ) (error9:ℝ) := by
  convert wheel_density9 using 2 <;> norm_num [rho9,error9]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C0P0D4Details
end SourceFineClass15C0P0D4Details
open SourceFineClass15C0P0D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C0P0D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 0 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P0 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P1 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P2 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P3 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P4 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P5 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P6 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P7 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P8 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P9 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P10 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P11 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P12 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P13 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P14 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P15 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C0P0D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 0 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P128D4Details
end SourceFineClass15C1P128D4Details
open SourceFineClass15C1P128D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P128D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 128 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P128 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P129 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P130 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P131 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P132 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P133 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P134 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P135 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P136 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P137 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P138 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P139 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P140 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P141 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P142 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P143 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P128D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 128 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P208D4Details
end SourceFineClass15C1P208D4Details
open SourceFineClass15C1P208D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P208D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 208 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P208 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P209 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P210 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P211 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P212 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P213 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P214 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P215 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P216 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P217 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P218 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P219 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P220 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P221 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P222 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P223 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P208D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 208 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C2P256D4Details
end SourceFineClass15C2P256D4Details
open SourceFineClass15C2P256D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C2P256D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 256 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P256 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P257 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P258 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P259 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P260 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P261 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P262 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P263 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P264 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P265 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P266 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P267 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P268 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P269 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P270 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P271 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C2P256D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 256 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C3P112D4Details
end SourceFineClass15C3P112D4Details
open SourceFineClass15C3P112D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C3P112D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 112 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P112 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P113 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P114 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P115 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P116 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P117 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P118 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P119 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P120 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P121 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P122 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P123 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P124 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P125 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P126 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P127 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C3P112D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 112 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C4P240D4Details
end SourceFineClass15C4P240D4Details
open SourceFineClass15C4P240D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C4P240D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 240 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P240 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P241 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P242 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P243 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P244 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P245 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P246 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P247 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P248 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P249 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P250 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P251 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P252 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P253 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P254 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P255 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C4P240D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 240 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C6P0D4Details
end SourceFineClass15C6P0D4Details
open SourceFineClass15C6P0D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C6P0D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 6) 0 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P0 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P1 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P2 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P3 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P4 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P5 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P6 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P7 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P8 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P9 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P10 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P11 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P12 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P13 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P14 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 6)) fineVerified15P15 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C6P0D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 6) 0 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.AtomTuples PrimePowerAP.Cyclic
open PrimePowerAP.WordOps PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.Boxes
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers

namespace SourceRefinedRead9Details
end SourceRefinedRead9Details
open SourceRefinedRead9Details

private theorem SourceRefinedRead9Details.zero_below9 {k a i : ℕ} (hi : i < k*atomBase9) :
    count 9 (10^9) (logBin 1048576) k a i = 0 := by
  rw [count_tuples]
  apply sum_eq_zero
  intro t _
  rw [index_shift atom_base9_eq.ge t]
  exact ite_eq_right (by intro h; omega)

theorem refined_prefix9 {k c : ℕ} (hc : c < 6) (n d : ℕ) :
    (∑ i ∈ range n, (i+d)*count 9 (10^9) (logBin 1048576) k (res 9 c) i) =
      moment (k*atomBase9+d) (refinedPoly9 k c).coeff (n-k*atomBase9) := by
  let b := k*atomBase9
  by_cases hb : b ≤ n
  · have hz : (∑ i ∈ range b, (i+d)*count 9 (10^9) (logBin 1048576) k (res 9 c) i) = 0 :=
      sum_eq_zero fun i hi => by rw [zero_below9 (mem_range.mp hi),mul_zero]
    conv_lhs => rw [show n=b+(n-b) by omega,sum_range_add,hz,zero_add]
    apply sum_congr rfl
    intro i _
    rw [refinedPoly9_coeff hc]
    dsimp only [b]
    ring
  · have hz : n-k*atomBase9=0 := by change n-b=0; omega
    rw [hz]
    simp only [moment,range_zero,sum_empty]
    exact sum_eq_zero fun i hi => by rw [zero_below9 ((mem_range.mp hi).trans (lt_of_not_ge hb)),mul_zero]

def refinedMoment9 {k : ℕ} (row : RefinedRow9 k) (c j : ℕ) (u : Bool) :=
  wideMoment 26 (j+1-delta u k-k*atomBase9) (k*atomBase9+beta u k) (row.data c)

theorem refinedMoment9_eq {k c j : ℕ} (row : RefinedRow9 k) (scalar : Scalar 9 k)
    (hk : k ≤ 7) (hc : c < 6) (hj : j ≤ 28973225) (u : Bool) :
    refinedMoment9 row c j u =
      ∑ i ∈ range (j+1-delta u k), (i+beta u k)*count 9 (10^9) (logBin 1048576) k (res 9 c) i := by
  have fit : Fits 26 (span9 k) (refinedPoly9 k c).coeff := by
    intro i hi
    rw [refinedPoly9_coeff hc]
    apply refined_class_fits (q:=9) (S:=1048576) (Or.inl rfl) (by decide) hc hk scalar
    have top : 28973225/2 ≤ Mesh.nodeBin 9 (Mesh.cellCount 9) := by decide +kernel
    unfold span9 at hi
    omega
  rw [refinedMoment9,refined_row_word row hk hc scalar,wideMoment_eq (by decide) le_rfl
    (show j+1-delta u k-k*atomBase9 ≤ span9 k by unfold span9; omega) (by omega) _ _ fit,
    refined_prefix9 hc]

structure RefinedFamily9 where
  rows : (m : Fin 7) → RefinedRow9 (m.val+1)
  scalar : (m : Fin 7) → Scalar 9 (m.val+1)

def refinedBox9 (f : RefinedFamily9) (c j m : ℕ) : Box :=
  if h : m < 7 then
    ⟨refinedMoment9 (f.rows ⟨m,h⟩) c j false,refinedMoment9 (f.rows ⟨m,h⟩) c j true⟩
  else ⟨0,0⟩

def refinedShort9 (f : RefinedFamily9) (c j : ℕ) : Box :=
  Boxes.sum (range 7) (fun m => times (ShortInt.coeff m) (refinedBox9 f c j m))

theorem refinedShort9_eq (f : RefinedFamily9) {c j : ℕ} (hc : c < 6) (top : j ≤ 28973225) :
    refinedShort9 f c j = ShortInt.shortBox 1048576 9 (10^9) (res 9 c) j := by
  have term (m : ℕ) (hm : m < 7) : refinedBox9 f c j m = ShortInt.row 1048576 9 (10^9) (m+1) (res 9 c) j := by
    have eqn : (range (j+1)).filter (fun i => i+(m+1) ≤ j) = range (j+1-(m+1)) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    simp only [refinedBox9,dite_eq_left hm,refinedMoment9_eq _ (f.scalar ⟨m,hm⟩)
      (show m+1 ≤ 7 by omega) hc top,ShortInt.row,delta,beta,Bool.false_eq_true,ite_false,ite_true,
      Nat.add_zero,Nat.sub_zero,eqn]
  simp only [refinedShort9,ShortInt.shortBox,LogShort.terms,Boxes.sum,Box.mk.injEq]
  constructor <;> apply sum_congr rfl <;> intro m hm <;> rw [term m (mem_range.mp hm)]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density15Certificate : PLift (ErrorBound 15 LogShort.wheel (2388787200/131710070791) (57161152/323323)) :=
  ⟨by
  have origin : ShiftLimits 15 646646 207360 3365212 3572572 53588580 172439 (prefixStage646646.count 1) := by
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

theorem wheel_density15 : ErrorBound 15 LogShort.wheel (2388787200/131710070791) (57161152/323323) := wheel_density15Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow9D2 : GridRow grid9 2 :=
  memoGridRow cyclotomicProduct9D2 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn9D2C0
    | ⟨1, _⟩ => cyclotomicColumn9D2C1
    | ⟨2, _⟩ => cyclotomicColumn9D2C2
    | ⟨3, _⟩ => cyclotomicColumn9D2C3
    | ⟨4, _⟩ => cyclotomicColumn9D2C4
    | ⟨5, _⟩ => cyclotomicColumn9D2C5
    | ⟨k+6, hk⟩ => False.elim (by change k+6 < 6 at hk; omega))

noncomputable def row9_2 : GridRow grid9 2 := cyclotomicRow9D2

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def DiscrepancyRange9 (first count : ℕ) : Prop :=
  ∀ a : Fin 9, a.val.Coprime 9 → ∀ i : Fin count, discrepancyCheck9 a.val (first+i.val)=true

theorem discrepancyRange9_join {first left right : ℕ}
    (l : DiscrepancyRange9 first left) (r : DiscrepancyRange9 (first+left) right) :
    DiscrepancyRange9 first (left+right) := by
  intro a ha i
  by_cases h : i.val < left
  · exact l a ha ⟨i.val,h⟩
  · have u := i.isLt
    have z : i.val-left < right := by omega
    simpa only [show first+left+(i.val-left)=first+i.val by omega] using r a ha ⟨i.val-left,z⟩

theorem discrepancy9_of_range (h : DiscrepancyRange9 0 9858) :
    RankBand 9 (10^12/43) fastRank9 rho9 61 :=
  discrepancy9_from_pages fun a ha hc p hp => by simpa using h ⟨a,ha⟩ hc ⟨p,hp⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Long PrimePowerAP.LogShort

def tierError9 (n : ℕ) : ℚ := if n=0 then 61 else 61+184*(min n 28:ℕ)/(n:ℚ)

theorem tier_cost9 (n : ℕ) : (n:ℚ)*tierError9 n=n*61+184*(min n 28:ℕ) := by
  by_cases z : n=0
  · simp [z,tierError9]
  · have nz : (n:ℚ)≠0 := by exact_mod_cast z
    rw [tierError9,ite_eq_right z]
    field_simp <;> ring

namespace SourceTierBounds9Details
end SourceTierBounds9Details
open SourceTierBounds9Details

private theorem SourceTierBounds9Details.small_count9 (x : ℕ) :
    (smallDivisors 181 x).card ≤ min (tailDivs x).card 28 := by
  apply le_min
  · apply card_le_card
    intro d hd
    obtain ⟨m,h,_⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨m,h⟩
  · let s := (Icc 2 180).filter (fun d => d.Coprime wheel)
    have size : s.card=28 := by decide +kernel
    rw [← size]
    apply card_le_card
    intro d hd
    obtain ⟨m,h,cap⟩ := mem_filter.mp hd
    have e := mem_filter.mp m
    have dp := (mem_Icc.mp e.1).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e.2⟩

theorem tier_rank9 (band : RankBand 9 (10^12/181) fastRank9 rho9 61) {a x : ℕ}
    (ha : a < 9) (hc : a.Coprime 9) (hu : x ≤ 10^12) :
    |(signedRank 9 a x fastRank9:ℚ)-rankModel 9 a x fastRank9 rho9| ≤
      (tailDivs x).card*tierError9 (bucketFor (x/10^9)-1) := by
  have full := rankBand_of_uniform (lim:=x) fastRank9_correct (by decide) (by decide) sample_density9
  have both := signedRank_tier (q:=9) (by decide) ha hc hu (by decide : 0 < 181) band full
  rw [← tailCount_eq hu,tier_cost9]
  apply both.trans
  refine add_le_add le_rfl ?_
  have err : error9-61 ≤ 184 := by decide +kernel
  have cnt : ((smallDivisors 181 x).card:ℚ) ≤ (min (tailDivs x).card 28:ℕ) := by exact_mod_cast small_count9 x
  calc
    _ ≤ ((smallDivisors 181 x).card:ℚ)*184 := mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _)
    _ ≤ (min (tailDivs x).card 28:ℕ)*184 := mul_le_mul_of_nonneg_right cnt (by norm_num)
    _ = _ := by ring

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Cyclic PrimePowerAP.BinTransfer PrimePowerAP.PackedPower
open PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.MomentWords PrimePowerAP.NodeMoments
open PrimePowerAP.ScalarLayers PrimePowerAP.Boxes

namespace SourceRefinedSamples9Details
end SourceRefinedSamples9Details
open SourceRefinedSamples9Details

private theorem SourceRefinedSamples9Details.refined_fit {k c : ℕ} (hc : c < 6) (hk : k ≤ 7) (scalar : Scalar 9 k) :
    Fits 26 (span9 k) (refinedPoly9 k c).coeff := by
  intro i hi
  rw [refinedPoly9_coeff hc]
  apply refined_class_fits (q:=9) (S:=1048576) (Or.inl rfl) (by decide) hc hk scalar
  have top : 28973225/2 ≤ Mesh.nodeBin 9 (Mesh.cellCount 9) := by decide +kernel
  unfold span9 at hi
  omega

private theorem SourceRefinedSamples9Details.row_moment9 {k c j : ℕ} (hc : c < 6) (hk : k ≤ 7) (hj : j ≤ 28973225)
    (row : RefinedRow9 k) (scalar : Scalar 9 k) (u : Bool) :
    refinedMoment9 row c j u = moment (k*atomBase9+beta u k) (refinedPoly9 k c).coeff
      (j+1-delta u k-k*atomBase9) := by
  rw [refinedMoment9_eq row scalar hk hc hj,refined_prefix9 hc]

theorem refined_moment_bound9 {k c j : ℕ} (hc : c < 6) (hk : k ≤ 7) (hj : j ≤ 28973225)
    (row : RefinedRow9 k) (scalar : Scalar 9 k) (u : Bool) : refinedMoment9 row c j u ≤ 2^77 := by
  rw [row_moment9 hc hk hj row scalar]
  let n := j+1-delta u k-k*atomBase9
  have fit := refined_fit hc hk scalar
  have b : beta u k ≤ k := by cases u <;> simp [beta]
  have off : k*atomBase9+beta u k ≤ 2^25 := by unfold atomBase9; omega
  have room : n ≤ span9 k := by unfold n span9; omega
  have size : n ≤ 2^25 := by unfold n; omega
  have bound (i : ℕ) (hi : i < n) :
      (k*atomBase9+beta u k+i)*(refinedPoly9 k c).coeff i ≤ (2^26)*(2^26) :=
    Nat.mul_le_mul ((Nat.add_le_add off (hi.le.trans size)).trans (by decide : 2^25+2^25 ≤ 2^26))
      (fit i (hi.trans_le room)).le
  exact (total_cap bound).trans ((Nat.mul_le_mul_right _ size).trans (by decide))

def refinedSampleWord9 {k : ℕ} (row : RefinedRow9 k) (c j depth len : ℕ) (u : Bool) :=
  let base := k*atomBase9
  if base+delta u k ≤ j+1 then
    wideSamples 26 depth len (j+1-delta u k-base) (base+beta u k) (row.data c)
  else if j+4*len+1 ≤ base then 0
  else packed 104 (len+1) (fun i => refinedMoment9 row c (j+4*i) u)

private theorem SourceRefinedSamples9Details.start_offset {base extra shift j : ℕ} (h : base+shift ≤ j+1)
    (hs : extra ≤ 7) (hj : j ≤ 28973225) : base+extra+(j+1-shift-base) ≤ 2^25 := by omega

theorem refinedSampleWord9_eq {k c j depth len : ℕ} (hc : c < 6) (hk : k ≤ 7)
    (top : j+4*len ≤ 28973225) (cap : 4*len ≤ 2^24) (size : len ≤ 2^depth)
    (row : RefinedRow9 k) (scalar : Scalar 9 k) (u : Bool) :
    refinedSampleWord9 row c j depth len u =
      packed 104 (len+1) (fun i => refinedMoment9 row c (j+4*i) u) := by
  unfold refinedSampleWord9
  dsimp only
  split
  · next h =>
      have b : beta u k ≤ k := by cases u <;> simp [beta]
      rw [refined_row_word row hk hc scalar,
        wideSamples_eq (start:=j+1-delta u k-k*atomBase9) (offset:=k*atomBase9+beta u k)
          (by decide) le_rfl (show j+1-delta u k-k*atomBase9+4*len ≤ span9 k by unfold span9; omega)
          ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (by omega : j+1 ≤ 2^25)))
          (start_offset h (b.trans hk) (by omega)) cap size _ (refined_fit hc hk scalar)]
      apply pack_congr
      intro i hi
      rw [row_moment9 hc hk (by omega) row scalar]
      congr 1 <;> omega
  · split
    · next h =>
        symm
        unfold packed word
        apply sum_eq_zero
        intro i hi
        have lim := mem_range.mp hi
        change refinedMoment9 row c (j+4*i) u * (2^104)^i=0
        rw [row_moment9 (j:=j+4*i) hc hk (by omega) row scalar u,
          show j+4*i+1-delta u k-k*atomBase9=0 by omega]
        simp [moment]
    · rfl

structure RefinedBatch9 (j len c : ℕ) where
  family : RefinedFamily9
  data : Fin 7 → Bool → ℕ
  valid : ∀ m u, data m u = packed 104 (len+1) (fun i => refinedMoment9 (family.rows m) c (j+4*i) u)

def makeRefinedBatch9 {c j depth len : ℕ} (hc : c < 6) (top : j+4*len ≤ 28973225) (cap : 4*len ≤ 2^24)
    (size : len ≤ 2^depth) (f : RefinedFamily9) : RefinedBatch9 j len c where
  family := f
  data m u := refinedSampleWord9 (f.rows m) c j depth len u
  valid m u := refinedSampleWord9_eq hc m.isLt top cap size (f.rows m) (f.scalar m) u

def batchRefinedShort9 {j len c : ℕ} (b : RefinedBatch9 j len c) (i : ℕ) :=
  Boxes.sum (range 7) fun m => times (ShortInt.coeff m) <|
    if h : m < 7 then ⟨lane 104 i (b.data ⟨m,h⟩ false),lane 104 i (b.data ⟨m,h⟩ true)⟩ else ⟨0,0⟩

theorem batchRefinedShort9_eq {j len c i : ℕ} (b : RefinedBatch9 j len c) (hc : c < 6)
    (top : j+4*len ≤ 28973225) (hi : i ≤ len) :
    batchRefinedShort9 b i = ShortInt.shortBox 1048576 9 (10^9) (res 9 c) (j+4*i) := by
  rw [← refinedShort9_eq b.family hc (by omega)]
  have cell (m : Fin 7) (u : Bool) :
      lane 104 i (b.data m u) = refinedMoment9 (b.family.rows m) c (j+4*i) u := by
    rw [b.valid]
    exact lane_word _ _ _ (fun t ht => (refined_moment_bound9 hc m.isLt (by omega)
      (b.family.rows m) (b.family.scalar m) u).trans_lt (by decide)) (by omega)
  simp only [batchRefinedShort9,refinedShort9,refinedBox9,cell]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def savedRow9_2 : RefinedRow9 2 := SortedRows.asRefinedRow9 SortedRows.row9_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

theorem discrepancy_prefix9 {limit pages : ℕ} (cover : limit ≤ (9*64)*(pages*2^12))
    (checks : DiscrepancyRange9 0 pages) : RankBand 9 limit fastRank9 rho9 61 := by
  have shift : ∀ a : Fin 9, 9*(discrepancyOffset9 a.val+1) ≡ a.val [MOD discrepancyPrimes9.prod] := by
    decide +kernel
  exact rankBand_of_pages (ps:=discrepancyPrimes9) (off:=discrepancyOffset9) (k:=12) (pages:=pages)
    (num:=28665446400) (den:=131710070791) (err:=47) fastRank9_correct (by decide) (by decide)
    (fun a ha => shift ⟨a,ha⟩) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover
    (fun a ha hc p hp => by simpa only [Nat.zero_add,discrepancyCheck9] using checks ⟨a,ha⟩ hc ⟨p,hp⟩)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceRankWalk9Details
end SourceRankWalk9Details
open SourceRankWalk9Details

set_option maxRecDepth 50000 in
private noncomputable def SourceRankWalk9Details.shift9Certificate : PLift (∀ a : Fin 9, 9*(discrepancyOffset9 a.val+1) ≡ a.val [MOD discrepancyPrimes9.prod]) :=
  ⟨by decide +kernel⟩

private theorem SourceRankWalk9Details.shift9 : ∀ a : Fin 9, 9*(discrepancyOffset9 a.val+1) ≡ a.val [MOD discrepancyPrimes9.prod] := SourceRankWalk9Details.shift9Certificate.down

noncomputable def walkCheck9 (start size : ℕ) :=
  checkPages (fun a => if a.Coprime 9 then
    rankRecipe.walk (discrepancyOffset9 a) 28665446400 131710070791 47 discrepancyPrimes9 size start (fastRank9 a (9*(262144*start))) else true) 0 9

theorem rangeOfWalk9 {start size : ℕ} (ok : walkCheck9 start size=true) : DiscrepancyRange9 start size := by
  intro a ha i
  have checks := checkPages_sound ok a
  simp only [Nat.zero_add,ite_eq_left ha] at checks
  exact rankRecipe.walk_sound fastRank9_correct (by decide) a.isLt ha (by decide) (shift9 a) (by decide) size start checks i

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Cyclic PrimePowerAP.Boxes PrimePowerAP.BinTransfer

namespace SourceFineBounds9Details
end SourceFineBounds9Details
open SourceFineBounds9Details

set_option maxRecDepth 50000 in
private noncomputable def SourceFineBounds9Details.slopes9Certificate : PLift (∀ k : Fin 157,
    (fineSlope9 k.val:ℚ)/2^40=Bucket9.coefficient k.val ∧ (0 < k.val → 2^20 ≤ fineSlope9 k.val)) :=
  ⟨by
  decide +kernel⟩

private theorem SourceFineBounds9Details.slopes9 : ∀ k : Fin 157,
    (fineSlope9 k.val:ℚ)/2^40=Bucket9.coefficient k.val ∧ (0 < k.val → 2^20 ≤ fineSlope9 k.val) := SourceFineBounds9Details.slopes9Certificate.down

private noncomputable def SourceFineBounds9Details.reduced9Certificate : PLift (∀ c : Fin 6, res 9 c.val < 9 ∧ (res 9 c.val).Coprime 9) :=
  ⟨by decide +kernel⟩

private theorem SourceFineBounds9Details.reduced9 : ∀ c : Fin 6, res 9 c.val < 9 ∧ (res 9 c.val).Coprime 9 := SourceFineBounds9Details.reduced9Certificate.down

def lowerFine9 (j x : ℕ) (b : Box) : ℚ :=
  let k := bucketFor (x/10^9)
  modelLow 1048576 b (affineEnd false 1048576 j x ((fineSlope9 k:ℚ)/2^40)
    (fineAllowance9 k+1:ℕ) (fineOffset9 false k)) 245

def upperFine9 (j x : ℕ) (b : Box) : ℚ :=
  let k := bucketFor (x/10^9)
  modelHigh 1048576 j b (affineEnd true 1048576 j x ((fineSlope9 k:ℚ)/2^40)
    (fineAllowance9 k+1:ℕ) (fineOffset9 true k)) 245

theorem fine_bounds9 (rank : RankBand 9 (10^12/181) fastRank9 rho9 61) (c : Fin 6)
    {x j : ℕ} (hx : 0 < x) (hu : x ≤ 10^12) (hj : logBin 1048576 x=j)
    {b : Box} (hb : b=ShortInt.shortBox 1048576 9 (10^9) (res 9 c.val) j) :
    (lowerFine9 j x b:ℝ) ≤ FiniteBand.psi 9 (res 9 c.val) x ∧
    FiniteBand.psi 9 (res 9 c.val) x ≤ (upperFine9 j x b:ℝ) := by
  let k := bucketFor (x/10^9)
  have lim : x/10^9 ≤ 1000 := (Nat.div_le_div_right hu).trans (by decide)
  obtain ⟨ha,hc⟩ := reduced9 c
  have kb : k=divisorIndex (x/10^9) := bucketFor_eq lim
  have cap := (divisor_rep ⟨x/10^9,by omega⟩).2.2
  change divisorIndex (x/10^9) ≤ 156 at cap
  have val := (slopes9 ⟨k,by omega⟩).1
  obtain ⟨sl,su,fl,fu⟩ := Bucket9.lookup ha hc lim
  rw [← kb] at sl su fl fu
  have low : (⌊Bucket9.offsetLow k⌋:ℚ) ≤ fixedOffset false 9 (res 9 c.val) (x/10^9) fastRank9 rho9 :=
    (Int.floor_le _).trans fl
  have high := fu.trans (Int.le_ceil (Bucket9.offsetHigh k))
  have en : error9 ≤ 245 := by decide +kernel
  have per : rho9 ≤ 1 := by decide +kernel
  have allot : error9+((bucketFor (x/10^9)-1:ℕ):ℚ)*(rho9+tierError9 (bucketFor (x/10^9)-1)) ≤
      (fineAllowance9 k:ℚ) := by
    change error9+((k-1:ℕ):ℚ)*(rho9+tierError9 (k-1)) ≤ (fineAllowance9 k:ℚ)
    unfold fineAllowance9
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [mul_add,tier_cost9]
    linarith only [en,mul_le_mul_of_nonneg_left per (Nat.cast_nonneg (α:=ℚ) (k-1))]
  obtain ⟨l,u⟩ := rounded_points_of_rank_error fastRank9_correct (by decide) (by decide) (by decide) ha hc
    (by decide +kernel) sample_density9 (by decide +kernel) (tier_rank9 rank ha hc hu) hx hu hj hb sl su low high allot
  have lm {t : ℚ} : modelLow 1048576 b t 245 ≤ modelLow 1048576 b t error9 := by unfold modelLow; linarith
  have um {t : ℚ} : modelHigh 1048576 j b t error9 ≤ modelHigh 1048576 j b t 245 := by unfold modelHigh; linarith
  unfold lowerFine9 upperFine9
  change (modelLow _ _ (affineEnd _ _ _ _ ((fineSlope9 k:ℚ)/2^40) _ _) _:ℝ) ≤ _ ∧
    _ ≤ (modelHigh _ _ _ (affineEnd _ _ _ _ ((fineSlope9 k:ℚ)/2^40) _ _) _:ℝ)
  rw [val]
  simp only [fineOffset9,Bool.false_eq_true,ite_false,ite_true,Int.cast_sub,Int.cast_one,Int.cast_add,Nat.cast_add,Nat.cast_one]
  exact ⟨(Rat.cast_le.mpr lm).trans l,u.trans (Rat.cast_le.mpr um)⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Boxes PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.SignedRows

def batchSide9 {j len c : ℕ} (b : RefinedBatch9 j len c) (upper minus : Bool) (i : ℕ) :=
  part minus (fun m => refinedMoment9 (b.family.rows m) c (j+4*i) (upper.xor minus))

theorem batchSide9_bound {j len c i : ℕ} (b : RefinedBatch9 j len c) (hc : c < 6)
    (top : j+4*len ≤ 28973225) (hi : i < len+1) (upper minus : Bool) :
    batchSide9 b upper minus i ≤ 2^89 :=
  side_bound _ (fun m => refined_moment_bound9 hc m.isLt (by omega) _ (b.family.scalar m) _) minus

namespace SourceBatchSigns9Details
end SourceBatchSigns9Details
open SourceBatchSigns9Details

private def SourceBatchSigns9Details.momentSum (f : Fin 7 → Bool → ℕ) :=
  Boxes.sum (range 7) fun m => Boxes.times (ShortInt.coeff m)
    (if h : m < 7 then ⟨f ⟨m,h⟩ false,f ⟨m,h⟩ true⟩ else ⟨0,0⟩)

private theorem SourceBatchSigns9Details.signed_sum (f : Fin 7 → Bool → ℕ) (u : Bool) :
    (part false (fun m => f m (u.xor false)) : ℤ)-part true (fun m => f m (u.xor true)) =
      (if u then (momentSum f).hi else (momentSum f).lo) := by
  cases u <;> norm_num [part,positive,negative,momentSum,Boxes.sum,Finset.sum_range_succ,ShortInt.coeff,Boxes.times] <;> ring!

theorem batchSide9_diff {j len c i : ℕ} (b : RefinedBatch9 j len c) (hc : c < 6)
    (top : j+4*len ≤ 28973225) (hi : i < len+1) (upper : Bool) :
    (batchSide9 b upper false i:ℤ)-batchSide9 b upper true i=
      (if upper then (batchRefinedShort9 b i).hi else (batchRefinedShort9 b i).lo) := by
  rw [batchRefinedShort9_eq b hc top (by omega),← refinedShort9_eq b.family hc (by omega)]
  let v (m : Fin 7) (u : Bool) := refinedMoment9 (b.family.rows m) c (j+4*i) u
  have box : refinedShort9 b.family c (j+4*i)=momentSum v := rfl
  rw [box]
  exact signed_sum v upper

theorem batchSignedCheck9 {j len c i : ℕ} (b : RefinedBatch9 j len c) (hc : c < 6)
    (top : j+4*len ≤ 28973225) (hi : i < len+1) (upper : Bool) (f : ℕ → ℤ) (target : ℕ)
    (eqn : target=packed 104 (len+1) (fun k => clippedTarget (f k)))
    (ok : signedWordCheck upper 104 (len+1) target (sideWord b.data upper false) (sideWord b.data upper true)=true) :
    if upper then (batchRefinedShort9 b i).hi ≤ f i else f i ≤ (batchRefinedShort9 b i).lo := by
  let v (m : Fin 7) (u : Bool) (k : ℕ) := refinedMoment9 (b.family.rows m) c (j+4*k) u
  rw [eqn,sideWord_eq v _ b.valid,sideWord_eq v _ b.valid] at ok
  have bounds (minus : Bool) (k : ℕ) (hk : k < len+1) := batchSide9_bound b hc top hk upper minus
  have both := signedWordCheck_sound (by decide : 96 ≤ 104) hi (batchSide9 b upper false) (batchSide9 b upper true)
    (fun k => clippedTarget (f k)) (bounds false) (bounds true) (fun k _ => clippedTarget_bound _) upper ok
  have side := batchSide9_diff b hc top hi upper
  cases upper
  · simp only [Bool.false_eq_true,ite_false] at both side ⊢
    exact (clippedTarget_lower (bounds false i hi) both).trans_eq side
  · simp only [ite_true] at both side ⊢
    exact side.symm.trans_le (clippedTarget_upper (bounds true i hi) both)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP


namespace SourceDiscrepancyBlock9Part1Details
end SourceDiscrepancyBlock9Part1Details
open SourceDiscrepancyBlock9Part1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part8Certificate : PLift (DiscrepancyRange9 8 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part8 : DiscrepancyRange9 8 8 := SourceDiscrepancyBlock9Part1Details.part8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part16Certificate : PLift (DiscrepancyRange9 16 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part16 : DiscrepancyRange9 16 8 := SourceDiscrepancyBlock9Part1Details.part16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part24Certificate : PLift (DiscrepancyRange9 24 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part24 : DiscrepancyRange9 24 8 := SourceDiscrepancyBlock9Part1Details.part24Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part32Certificate : PLift (DiscrepancyRange9 32 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part32 : DiscrepancyRange9 32 8 := SourceDiscrepancyBlock9Part1Details.part32Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part40Certificate : PLift (DiscrepancyRange9 40 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part40 : DiscrepancyRange9 40 8 := SourceDiscrepancyBlock9Part1Details.part40Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part48Certificate : PLift (DiscrepancyRange9 48 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part48 : DiscrepancyRange9 48 8 := SourceDiscrepancyBlock9Part1Details.part48Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part56Certificate : PLift (DiscrepancyRange9 56 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part56 : DiscrepancyRange9 56 8 := SourceDiscrepancyBlock9Part1Details.part56Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part64Certificate : PLift (DiscrepancyRange9 64 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part64 : DiscrepancyRange9 64 8 := SourceDiscrepancyBlock9Part1Details.part64Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part72Certificate : PLift (DiscrepancyRange9 72 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part72 : DiscrepancyRange9 72 8 := SourceDiscrepancyBlock9Part1Details.part72Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part80Certificate : PLift (DiscrepancyRange9 80 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part80 : DiscrepancyRange9 80 8 := SourceDiscrepancyBlock9Part1Details.part80Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part88Certificate : PLift (DiscrepancyRange9 88 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part88 : DiscrepancyRange9 88 8 := SourceDiscrepancyBlock9Part1Details.part88Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part96Certificate : PLift (DiscrepancyRange9 96 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part96 : DiscrepancyRange9 96 8 := SourceDiscrepancyBlock9Part1Details.part96Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part104Certificate : PLift (DiscrepancyRange9 104 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part104 : DiscrepancyRange9 104 8 := SourceDiscrepancyBlock9Part1Details.part104Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part112Certificate : PLift (DiscrepancyRange9 112 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part112 : DiscrepancyRange9 112 8 := SourceDiscrepancyBlock9Part1Details.part112Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part120Certificate : PLift (DiscrepancyRange9 120 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part120 : DiscrepancyRange9 120 8 := SourceDiscrepancyBlock9Part1Details.part120Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part128Certificate : PLift (DiscrepancyRange9 128 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part128 : DiscrepancyRange9 128 8 := SourceDiscrepancyBlock9Part1Details.part128Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part136Certificate : PLift (DiscrepancyRange9 136 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part136 : DiscrepancyRange9 136 8 := SourceDiscrepancyBlock9Part1Details.part136Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part144Certificate : PLift (DiscrepancyRange9 144 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part144 : DiscrepancyRange9 144 8 := SourceDiscrepancyBlock9Part1Details.part144Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part152Certificate : PLift (DiscrepancyRange9 152 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part152 : DiscrepancyRange9 152 8 := SourceDiscrepancyBlock9Part1Details.part152Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part160Certificate : PLift (DiscrepancyRange9 160 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part160 : DiscrepancyRange9 160 8 := SourceDiscrepancyBlock9Part1Details.part160Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part168Certificate : PLift (DiscrepancyRange9 168 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part168 : DiscrepancyRange9 168 8 := SourceDiscrepancyBlock9Part1Details.part168Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part176Certificate : PLift (DiscrepancyRange9 176 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part176 : DiscrepancyRange9 176 8 := SourceDiscrepancyBlock9Part1Details.part176Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part184Certificate : PLift (DiscrepancyRange9 184 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part184 : DiscrepancyRange9 184 8 := SourceDiscrepancyBlock9Part1Details.part184Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part192Certificate : PLift (DiscrepancyRange9 192 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part192 : DiscrepancyRange9 192 8 := SourceDiscrepancyBlock9Part1Details.part192Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part200Certificate : PLift (DiscrepancyRange9 200 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part200 : DiscrepancyRange9 200 8 := SourceDiscrepancyBlock9Part1Details.part200Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part208Certificate : PLift (DiscrepancyRange9 208 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part208 : DiscrepancyRange9 208 8 := SourceDiscrepancyBlock9Part1Details.part208Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part216Certificate : PLift (DiscrepancyRange9 216 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part216 : DiscrepancyRange9 216 8 := SourceDiscrepancyBlock9Part1Details.part216Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part224Certificate : PLift (DiscrepancyRange9 224 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part224 : DiscrepancyRange9 224 8 := SourceDiscrepancyBlock9Part1Details.part224Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part232Certificate : PLift (DiscrepancyRange9 232 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part232 : DiscrepancyRange9 232 8 := SourceDiscrepancyBlock9Part1Details.part232Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part240Certificate : PLift (DiscrepancyRange9 240 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part240 : DiscrepancyRange9 240 8 := SourceDiscrepancyBlock9Part1Details.part240Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part1Details.part248Certificate : PLift (DiscrepancyRange9 248 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part1Details.part248 : DiscrepancyRange9 248 8 := SourceDiscrepancyBlock9Part1Details.part248Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem discrepancyBlock9_1 : DiscrepancyRange9 8 248 :=
  (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part8 (discrepancyRange9_join part16 part24)) (discrepancyRange9_join (discrepancyRange9_join part32 part40) (discrepancyRange9_join part48 part56))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part64 part72) (discrepancyRange9_join part80 part88)) (discrepancyRange9_join (discrepancyRange9_join part96 part104) (discrepancyRange9_join part112 part120)))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part128 part136) (discrepancyRange9_join part144 part152)) (discrepancyRange9_join (discrepancyRange9_join part160 part168) (discrepancyRange9_join part176 part184))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part192 part200) (discrepancyRange9_join part208 part216)) (discrepancyRange9_join (discrepancyRange9_join part224 part232) (discrepancyRange9_join part240 part248)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP


namespace SourceDiscrepancyBlock9Part10Details
end SourceDiscrepancyBlock9Part10Details
open SourceDiscrepancyBlock9Part10Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2304Certificate : PLift (DiscrepancyRange9 2304 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2304 : DiscrepancyRange9 2304 8 := SourceDiscrepancyBlock9Part10Details.part2304Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2312Certificate : PLift (DiscrepancyRange9 2312 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2312 : DiscrepancyRange9 2312 8 := SourceDiscrepancyBlock9Part10Details.part2312Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2320Certificate : PLift (DiscrepancyRange9 2320 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2320 : DiscrepancyRange9 2320 8 := SourceDiscrepancyBlock9Part10Details.part2320Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2328Certificate : PLift (DiscrepancyRange9 2328 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2328 : DiscrepancyRange9 2328 8 := SourceDiscrepancyBlock9Part10Details.part2328Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2336Certificate : PLift (DiscrepancyRange9 2336 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2336 : DiscrepancyRange9 2336 8 := SourceDiscrepancyBlock9Part10Details.part2336Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2344Certificate : PLift (DiscrepancyRange9 2344 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2344 : DiscrepancyRange9 2344 8 := SourceDiscrepancyBlock9Part10Details.part2344Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2352Certificate : PLift (DiscrepancyRange9 2352 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2352 : DiscrepancyRange9 2352 8 := SourceDiscrepancyBlock9Part10Details.part2352Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2360Certificate : PLift (DiscrepancyRange9 2360 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2360 : DiscrepancyRange9 2360 8 := SourceDiscrepancyBlock9Part10Details.part2360Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2368Certificate : PLift (DiscrepancyRange9 2368 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2368 : DiscrepancyRange9 2368 8 := SourceDiscrepancyBlock9Part10Details.part2368Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2376Certificate : PLift (DiscrepancyRange9 2376 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2376 : DiscrepancyRange9 2376 8 := SourceDiscrepancyBlock9Part10Details.part2376Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2384Certificate : PLift (DiscrepancyRange9 2384 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2384 : DiscrepancyRange9 2384 8 := SourceDiscrepancyBlock9Part10Details.part2384Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2392Certificate : PLift (DiscrepancyRange9 2392 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2392 : DiscrepancyRange9 2392 8 := SourceDiscrepancyBlock9Part10Details.part2392Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2400Certificate : PLift (DiscrepancyRange9 2400 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2400 : DiscrepancyRange9 2400 8 := SourceDiscrepancyBlock9Part10Details.part2400Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2408Certificate : PLift (DiscrepancyRange9 2408 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2408 : DiscrepancyRange9 2408 8 := SourceDiscrepancyBlock9Part10Details.part2408Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2416Certificate : PLift (DiscrepancyRange9 2416 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2416 : DiscrepancyRange9 2416 8 := SourceDiscrepancyBlock9Part10Details.part2416Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2424Certificate : PLift (DiscrepancyRange9 2424 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2424 : DiscrepancyRange9 2424 8 := SourceDiscrepancyBlock9Part10Details.part2424Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2432Certificate : PLift (DiscrepancyRange9 2432 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2432 : DiscrepancyRange9 2432 8 := SourceDiscrepancyBlock9Part10Details.part2432Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2440Certificate : PLift (DiscrepancyRange9 2440 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2440 : DiscrepancyRange9 2440 8 := SourceDiscrepancyBlock9Part10Details.part2440Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2448Certificate : PLift (DiscrepancyRange9 2448 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2448 : DiscrepancyRange9 2448 8 := SourceDiscrepancyBlock9Part10Details.part2448Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2456Certificate : PLift (DiscrepancyRange9 2456 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2456 : DiscrepancyRange9 2456 8 := SourceDiscrepancyBlock9Part10Details.part2456Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2464Certificate : PLift (DiscrepancyRange9 2464 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2464 : DiscrepancyRange9 2464 8 := SourceDiscrepancyBlock9Part10Details.part2464Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2472Certificate : PLift (DiscrepancyRange9 2472 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2472 : DiscrepancyRange9 2472 8 := SourceDiscrepancyBlock9Part10Details.part2472Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2480Certificate : PLift (DiscrepancyRange9 2480 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2480 : DiscrepancyRange9 2480 8 := SourceDiscrepancyBlock9Part10Details.part2480Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2488Certificate : PLift (DiscrepancyRange9 2488 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2488 : DiscrepancyRange9 2488 8 := SourceDiscrepancyBlock9Part10Details.part2488Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2496Certificate : PLift (DiscrepancyRange9 2496 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2496 : DiscrepancyRange9 2496 8 := SourceDiscrepancyBlock9Part10Details.part2496Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2504Certificate : PLift (DiscrepancyRange9 2504 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2504 : DiscrepancyRange9 2504 8 := SourceDiscrepancyBlock9Part10Details.part2504Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2512Certificate : PLift (DiscrepancyRange9 2512 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2512 : DiscrepancyRange9 2512 8 := SourceDiscrepancyBlock9Part10Details.part2512Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2520Certificate : PLift (DiscrepancyRange9 2520 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2520 : DiscrepancyRange9 2520 8 := SourceDiscrepancyBlock9Part10Details.part2520Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2528Certificate : PLift (DiscrepancyRange9 2528 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2528 : DiscrepancyRange9 2528 8 := SourceDiscrepancyBlock9Part10Details.part2528Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2536Certificate : PLift (DiscrepancyRange9 2536 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2536 : DiscrepancyRange9 2536 8 := SourceDiscrepancyBlock9Part10Details.part2536Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2544Certificate : PLift (DiscrepancyRange9 2544 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2544 : DiscrepancyRange9 2544 8 := SourceDiscrepancyBlock9Part10Details.part2544Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part10Details.part2552Certificate : PLift (DiscrepancyRange9 2552 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part10Details.part2552 : DiscrepancyRange9 2552 8 := SourceDiscrepancyBlock9Part10Details.part2552Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem discrepancyBlock9_10 : DiscrepancyRange9 2304 256 :=
  (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part2304 part2312) (discrepancyRange9_join part2320 part2328)) (discrepancyRange9_join (discrepancyRange9_join part2336 part2344) (discrepancyRange9_join part2352 part2360))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part2368 part2376) (discrepancyRange9_join part2384 part2392)) (discrepancyRange9_join (discrepancyRange9_join part2400 part2408) (discrepancyRange9_join part2416 part2424)))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part2432 part2440) (discrepancyRange9_join part2448 part2456)) (discrepancyRange9_join (discrepancyRange9_join part2464 part2472) (discrepancyRange9_join part2480 part2488))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part2496 part2504) (discrepancyRange9_join part2512 part2520)) (discrepancyRange9_join (discrepancyRange9_join part2528 part2536) (discrepancyRange9_join part2544 part2552)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP


namespace SourceDiscrepancyBlock9Part2Details
end SourceDiscrepancyBlock9Part2Details
open SourceDiscrepancyBlock9Part2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part256Certificate : PLift (DiscrepancyRange9 256 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part256 : DiscrepancyRange9 256 8 := SourceDiscrepancyBlock9Part2Details.part256Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part264Certificate : PLift (DiscrepancyRange9 264 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part264 : DiscrepancyRange9 264 8 := SourceDiscrepancyBlock9Part2Details.part264Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part272Certificate : PLift (DiscrepancyRange9 272 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part272 : DiscrepancyRange9 272 8 := SourceDiscrepancyBlock9Part2Details.part272Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part280Certificate : PLift (DiscrepancyRange9 280 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part280 : DiscrepancyRange9 280 8 := SourceDiscrepancyBlock9Part2Details.part280Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part288Certificate : PLift (DiscrepancyRange9 288 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part288 : DiscrepancyRange9 288 8 := SourceDiscrepancyBlock9Part2Details.part288Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part296Certificate : PLift (DiscrepancyRange9 296 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part296 : DiscrepancyRange9 296 8 := SourceDiscrepancyBlock9Part2Details.part296Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part304Certificate : PLift (DiscrepancyRange9 304 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part304 : DiscrepancyRange9 304 8 := SourceDiscrepancyBlock9Part2Details.part304Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part312Certificate : PLift (DiscrepancyRange9 312 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part312 : DiscrepancyRange9 312 8 := SourceDiscrepancyBlock9Part2Details.part312Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part320Certificate : PLift (DiscrepancyRange9 320 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part320 : DiscrepancyRange9 320 8 := SourceDiscrepancyBlock9Part2Details.part320Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part328Certificate : PLift (DiscrepancyRange9 328 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part328 : DiscrepancyRange9 328 8 := SourceDiscrepancyBlock9Part2Details.part328Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part336Certificate : PLift (DiscrepancyRange9 336 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part336 : DiscrepancyRange9 336 8 := SourceDiscrepancyBlock9Part2Details.part336Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part344Certificate : PLift (DiscrepancyRange9 344 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part344 : DiscrepancyRange9 344 8 := SourceDiscrepancyBlock9Part2Details.part344Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part352Certificate : PLift (DiscrepancyRange9 352 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part352 : DiscrepancyRange9 352 8 := SourceDiscrepancyBlock9Part2Details.part352Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part360Certificate : PLift (DiscrepancyRange9 360 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part360 : DiscrepancyRange9 360 8 := SourceDiscrepancyBlock9Part2Details.part360Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part368Certificate : PLift (DiscrepancyRange9 368 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part368 : DiscrepancyRange9 368 8 := SourceDiscrepancyBlock9Part2Details.part368Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part376Certificate : PLift (DiscrepancyRange9 376 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part376 : DiscrepancyRange9 376 8 := SourceDiscrepancyBlock9Part2Details.part376Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part384Certificate : PLift (DiscrepancyRange9 384 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part384 : DiscrepancyRange9 384 8 := SourceDiscrepancyBlock9Part2Details.part384Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part392Certificate : PLift (DiscrepancyRange9 392 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part392 : DiscrepancyRange9 392 8 := SourceDiscrepancyBlock9Part2Details.part392Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part400Certificate : PLift (DiscrepancyRange9 400 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part400 : DiscrepancyRange9 400 8 := SourceDiscrepancyBlock9Part2Details.part400Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part408Certificate : PLift (DiscrepancyRange9 408 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part408 : DiscrepancyRange9 408 8 := SourceDiscrepancyBlock9Part2Details.part408Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part416Certificate : PLift (DiscrepancyRange9 416 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part416 : DiscrepancyRange9 416 8 := SourceDiscrepancyBlock9Part2Details.part416Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part424Certificate : PLift (DiscrepancyRange9 424 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part424 : DiscrepancyRange9 424 8 := SourceDiscrepancyBlock9Part2Details.part424Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part432Certificate : PLift (DiscrepancyRange9 432 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part432 : DiscrepancyRange9 432 8 := SourceDiscrepancyBlock9Part2Details.part432Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part440Certificate : PLift (DiscrepancyRange9 440 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part440 : DiscrepancyRange9 440 8 := SourceDiscrepancyBlock9Part2Details.part440Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part448Certificate : PLift (DiscrepancyRange9 448 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part448 : DiscrepancyRange9 448 8 := SourceDiscrepancyBlock9Part2Details.part448Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part456Certificate : PLift (DiscrepancyRange9 456 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part456 : DiscrepancyRange9 456 8 := SourceDiscrepancyBlock9Part2Details.part456Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part464Certificate : PLift (DiscrepancyRange9 464 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part464 : DiscrepancyRange9 464 8 := SourceDiscrepancyBlock9Part2Details.part464Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part472Certificate : PLift (DiscrepancyRange9 472 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part472 : DiscrepancyRange9 472 8 := SourceDiscrepancyBlock9Part2Details.part472Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part480Certificate : PLift (DiscrepancyRange9 480 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part480 : DiscrepancyRange9 480 8 := SourceDiscrepancyBlock9Part2Details.part480Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part488Certificate : PLift (DiscrepancyRange9 488 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part488 : DiscrepancyRange9 488 8 := SourceDiscrepancyBlock9Part2Details.part488Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part496Certificate : PLift (DiscrepancyRange9 496 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part496 : DiscrepancyRange9 496 8 := SourceDiscrepancyBlock9Part2Details.part496Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part2Details.part504Certificate : PLift (DiscrepancyRange9 504 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part2Details.part504 : DiscrepancyRange9 504 8 := SourceDiscrepancyBlock9Part2Details.part504Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem discrepancyBlock9_2 : DiscrepancyRange9 256 256 :=
  (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part256 part264) (discrepancyRange9_join part272 part280)) (discrepancyRange9_join (discrepancyRange9_join part288 part296) (discrepancyRange9_join part304 part312))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part320 part328) (discrepancyRange9_join part336 part344)) (discrepancyRange9_join (discrepancyRange9_join part352 part360) (discrepancyRange9_join part368 part376)))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part384 part392) (discrepancyRange9_join part400 part408)) (discrepancyRange9_join (discrepancyRange9_join part416 part424) (discrepancyRange9_join part432 part440))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part448 part456) (discrepancyRange9_join part464 part472)) (discrepancyRange9_join (discrepancyRange9_join part480 part488) (discrepancyRange9_join part496 part504)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP


namespace SourceDiscrepancyBlock9Part8Details
end SourceDiscrepancyBlock9Part8Details
open SourceDiscrepancyBlock9Part8Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1792Certificate : PLift (DiscrepancyRange9 1792 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1792 : DiscrepancyRange9 1792 8 := SourceDiscrepancyBlock9Part8Details.part1792Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1800Certificate : PLift (DiscrepancyRange9 1800 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1800 : DiscrepancyRange9 1800 8 := SourceDiscrepancyBlock9Part8Details.part1800Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1808Certificate : PLift (DiscrepancyRange9 1808 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1808 : DiscrepancyRange9 1808 8 := SourceDiscrepancyBlock9Part8Details.part1808Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1816Certificate : PLift (DiscrepancyRange9 1816 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1816 : DiscrepancyRange9 1816 8 := SourceDiscrepancyBlock9Part8Details.part1816Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1824Certificate : PLift (DiscrepancyRange9 1824 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1824 : DiscrepancyRange9 1824 8 := SourceDiscrepancyBlock9Part8Details.part1824Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1832Certificate : PLift (DiscrepancyRange9 1832 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1832 : DiscrepancyRange9 1832 8 := SourceDiscrepancyBlock9Part8Details.part1832Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1840Certificate : PLift (DiscrepancyRange9 1840 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1840 : DiscrepancyRange9 1840 8 := SourceDiscrepancyBlock9Part8Details.part1840Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1848Certificate : PLift (DiscrepancyRange9 1848 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1848 : DiscrepancyRange9 1848 8 := SourceDiscrepancyBlock9Part8Details.part1848Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1856Certificate : PLift (DiscrepancyRange9 1856 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1856 : DiscrepancyRange9 1856 8 := SourceDiscrepancyBlock9Part8Details.part1856Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1864Certificate : PLift (DiscrepancyRange9 1864 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1864 : DiscrepancyRange9 1864 8 := SourceDiscrepancyBlock9Part8Details.part1864Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1872Certificate : PLift (DiscrepancyRange9 1872 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1872 : DiscrepancyRange9 1872 8 := SourceDiscrepancyBlock9Part8Details.part1872Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1880Certificate : PLift (DiscrepancyRange9 1880 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1880 : DiscrepancyRange9 1880 8 := SourceDiscrepancyBlock9Part8Details.part1880Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1888Certificate : PLift (DiscrepancyRange9 1888 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1888 : DiscrepancyRange9 1888 8 := SourceDiscrepancyBlock9Part8Details.part1888Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1896Certificate : PLift (DiscrepancyRange9 1896 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1896 : DiscrepancyRange9 1896 8 := SourceDiscrepancyBlock9Part8Details.part1896Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1904Certificate : PLift (DiscrepancyRange9 1904 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1904 : DiscrepancyRange9 1904 8 := SourceDiscrepancyBlock9Part8Details.part1904Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1912Certificate : PLift (DiscrepancyRange9 1912 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1912 : DiscrepancyRange9 1912 8 := SourceDiscrepancyBlock9Part8Details.part1912Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1920Certificate : PLift (DiscrepancyRange9 1920 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1920 : DiscrepancyRange9 1920 8 := SourceDiscrepancyBlock9Part8Details.part1920Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1928Certificate : PLift (DiscrepancyRange9 1928 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1928 : DiscrepancyRange9 1928 8 := SourceDiscrepancyBlock9Part8Details.part1928Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1936Certificate : PLift (DiscrepancyRange9 1936 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1936 : DiscrepancyRange9 1936 8 := SourceDiscrepancyBlock9Part8Details.part1936Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1944Certificate : PLift (DiscrepancyRange9 1944 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1944 : DiscrepancyRange9 1944 8 := SourceDiscrepancyBlock9Part8Details.part1944Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1952Certificate : PLift (DiscrepancyRange9 1952 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1952 : DiscrepancyRange9 1952 8 := SourceDiscrepancyBlock9Part8Details.part1952Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1960Certificate : PLift (DiscrepancyRange9 1960 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1960 : DiscrepancyRange9 1960 8 := SourceDiscrepancyBlock9Part8Details.part1960Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1968Certificate : PLift (DiscrepancyRange9 1968 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1968 : DiscrepancyRange9 1968 8 := SourceDiscrepancyBlock9Part8Details.part1968Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1976Certificate : PLift (DiscrepancyRange9 1976 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1976 : DiscrepancyRange9 1976 8 := SourceDiscrepancyBlock9Part8Details.part1976Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1984Certificate : PLift (DiscrepancyRange9 1984 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1984 : DiscrepancyRange9 1984 8 := SourceDiscrepancyBlock9Part8Details.part1984Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part1992Certificate : PLift (DiscrepancyRange9 1992 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part1992 : DiscrepancyRange9 1992 8 := SourceDiscrepancyBlock9Part8Details.part1992Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part2000Certificate : PLift (DiscrepancyRange9 2000 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part2000 : DiscrepancyRange9 2000 8 := SourceDiscrepancyBlock9Part8Details.part2000Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part2008Certificate : PLift (DiscrepancyRange9 2008 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part2008 : DiscrepancyRange9 2008 8 := SourceDiscrepancyBlock9Part8Details.part2008Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part2016Certificate : PLift (DiscrepancyRange9 2016 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part2016 : DiscrepancyRange9 2016 8 := SourceDiscrepancyBlock9Part8Details.part2016Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part2024Certificate : PLift (DiscrepancyRange9 2024 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part2024 : DiscrepancyRange9 2024 8 := SourceDiscrepancyBlock9Part8Details.part2024Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part2032Certificate : PLift (DiscrepancyRange9 2032 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part2032 : DiscrepancyRange9 2032 8 := SourceDiscrepancyBlock9Part8Details.part2032Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part8Details.part2040Certificate : PLift (DiscrepancyRange9 2040 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part8Details.part2040 : DiscrepancyRange9 2040 8 := SourceDiscrepancyBlock9Part8Details.part2040Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem discrepancyBlock9_8 : DiscrepancyRange9 1792 256 :=
  (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part1792 part1800) (discrepancyRange9_join part1808 part1816)) (discrepancyRange9_join (discrepancyRange9_join part1824 part1832) (discrepancyRange9_join part1840 part1848))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part1856 part1864) (discrepancyRange9_join part1872 part1880)) (discrepancyRange9_join (discrepancyRange9_join part1888 part1896) (discrepancyRange9_join part1904 part1912)))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part1920 part1928) (discrepancyRange9_join part1936 part1944)) (discrepancyRange9_join (discrepancyRange9_join part1952 part1960) (discrepancyRange9_join part1968 part1976))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part1984 part1992) (discrepancyRange9_join part2000 part2008)) (discrepancyRange9_join (discrepancyRange9_join part2016 part2024) (discrepancyRange9_join part2032 part2040)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP


namespace SourceDiscrepancyBlock9Part9Details
end SourceDiscrepancyBlock9Part9Details
open SourceDiscrepancyBlock9Part9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2048Certificate : PLift (DiscrepancyRange9 2048 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2048 : DiscrepancyRange9 2048 8 := SourceDiscrepancyBlock9Part9Details.part2048Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2056Certificate : PLift (DiscrepancyRange9 2056 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2056 : DiscrepancyRange9 2056 8 := SourceDiscrepancyBlock9Part9Details.part2056Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2064Certificate : PLift (DiscrepancyRange9 2064 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2064 : DiscrepancyRange9 2064 8 := SourceDiscrepancyBlock9Part9Details.part2064Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2072Certificate : PLift (DiscrepancyRange9 2072 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2072 : DiscrepancyRange9 2072 8 := SourceDiscrepancyBlock9Part9Details.part2072Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2080Certificate : PLift (DiscrepancyRange9 2080 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2080 : DiscrepancyRange9 2080 8 := SourceDiscrepancyBlock9Part9Details.part2080Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2088Certificate : PLift (DiscrepancyRange9 2088 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2088 : DiscrepancyRange9 2088 8 := SourceDiscrepancyBlock9Part9Details.part2088Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2096Certificate : PLift (DiscrepancyRange9 2096 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2096 : DiscrepancyRange9 2096 8 := SourceDiscrepancyBlock9Part9Details.part2096Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2104Certificate : PLift (DiscrepancyRange9 2104 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2104 : DiscrepancyRange9 2104 8 := SourceDiscrepancyBlock9Part9Details.part2104Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2112Certificate : PLift (DiscrepancyRange9 2112 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2112 : DiscrepancyRange9 2112 8 := SourceDiscrepancyBlock9Part9Details.part2112Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2120Certificate : PLift (DiscrepancyRange9 2120 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2120 : DiscrepancyRange9 2120 8 := SourceDiscrepancyBlock9Part9Details.part2120Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2128Certificate : PLift (DiscrepancyRange9 2128 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2128 : DiscrepancyRange9 2128 8 := SourceDiscrepancyBlock9Part9Details.part2128Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2136Certificate : PLift (DiscrepancyRange9 2136 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2136 : DiscrepancyRange9 2136 8 := SourceDiscrepancyBlock9Part9Details.part2136Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2144Certificate : PLift (DiscrepancyRange9 2144 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2144 : DiscrepancyRange9 2144 8 := SourceDiscrepancyBlock9Part9Details.part2144Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2152Certificate : PLift (DiscrepancyRange9 2152 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2152 : DiscrepancyRange9 2152 8 := SourceDiscrepancyBlock9Part9Details.part2152Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2160Certificate : PLift (DiscrepancyRange9 2160 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2160 : DiscrepancyRange9 2160 8 := SourceDiscrepancyBlock9Part9Details.part2160Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2168Certificate : PLift (DiscrepancyRange9 2168 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2168 : DiscrepancyRange9 2168 8 := SourceDiscrepancyBlock9Part9Details.part2168Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2176Certificate : PLift (DiscrepancyRange9 2176 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2176 : DiscrepancyRange9 2176 8 := SourceDiscrepancyBlock9Part9Details.part2176Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2184Certificate : PLift (DiscrepancyRange9 2184 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2184 : DiscrepancyRange9 2184 8 := SourceDiscrepancyBlock9Part9Details.part2184Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2192Certificate : PLift (DiscrepancyRange9 2192 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2192 : DiscrepancyRange9 2192 8 := SourceDiscrepancyBlock9Part9Details.part2192Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2200Certificate : PLift (DiscrepancyRange9 2200 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2200 : DiscrepancyRange9 2200 8 := SourceDiscrepancyBlock9Part9Details.part2200Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2208Certificate : PLift (DiscrepancyRange9 2208 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2208 : DiscrepancyRange9 2208 8 := SourceDiscrepancyBlock9Part9Details.part2208Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2216Certificate : PLift (DiscrepancyRange9 2216 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2216 : DiscrepancyRange9 2216 8 := SourceDiscrepancyBlock9Part9Details.part2216Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2224Certificate : PLift (DiscrepancyRange9 2224 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2224 : DiscrepancyRange9 2224 8 := SourceDiscrepancyBlock9Part9Details.part2224Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2232Certificate : PLift (DiscrepancyRange9 2232 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2232 : DiscrepancyRange9 2232 8 := SourceDiscrepancyBlock9Part9Details.part2232Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2240Certificate : PLift (DiscrepancyRange9 2240 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2240 : DiscrepancyRange9 2240 8 := SourceDiscrepancyBlock9Part9Details.part2240Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2248Certificate : PLift (DiscrepancyRange9 2248 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2248 : DiscrepancyRange9 2248 8 := SourceDiscrepancyBlock9Part9Details.part2248Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2256Certificate : PLift (DiscrepancyRange9 2256 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2256 : DiscrepancyRange9 2256 8 := SourceDiscrepancyBlock9Part9Details.part2256Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2264Certificate : PLift (DiscrepancyRange9 2264 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2264 : DiscrepancyRange9 2264 8 := SourceDiscrepancyBlock9Part9Details.part2264Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2272Certificate : PLift (DiscrepancyRange9 2272 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2272 : DiscrepancyRange9 2272 8 := SourceDiscrepancyBlock9Part9Details.part2272Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2280Certificate : PLift (DiscrepancyRange9 2280 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2280 : DiscrepancyRange9 2280 8 := SourceDiscrepancyBlock9Part9Details.part2280Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2288Certificate : PLift (DiscrepancyRange9 2288 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2288 : DiscrepancyRange9 2288 8 := SourceDiscrepancyBlock9Part9Details.part2288Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock9Part9Details.part2296Certificate : PLift (DiscrepancyRange9 2296 8) :=
  ⟨rangeOfWalk9 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock9Part9Details.part2296 : DiscrepancyRange9 2296 8 := SourceDiscrepancyBlock9Part9Details.part2296Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem discrepancyBlock9_9 : DiscrepancyRange9 2048 256 :=
  (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part2048 part2056) (discrepancyRange9_join part2064 part2072)) (discrepancyRange9_join (discrepancyRange9_join part2080 part2088) (discrepancyRange9_join part2096 part2104))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part2112 part2120) (discrepancyRange9_join part2128 part2136)) (discrepancyRange9_join (discrepancyRange9_join part2144 part2152) (discrepancyRange9_join part2160 part2168)))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part2176 part2184) (discrepancyRange9_join part2192 part2200)) (discrepancyRange9_join (discrepancyRange9_join part2208 part2216) (discrepancyRange9_join part2224 part2232))) (discrepancyRange9_join (discrepancyRange9_join (discrepancyRange9_join part2240 part2248) (discrepancyRange9_join part2256 part2264)) (discrepancyRange9_join (discrepancyRange9_join part2272 part2280) (discrepancyRange9_join part2288 part2296)))))

end Goldbach.SmallCompositeAP
end

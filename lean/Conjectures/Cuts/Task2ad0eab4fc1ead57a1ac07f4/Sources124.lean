import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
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
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources12
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources120
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources29
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources43

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint9D3 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic9.plan (26*gridSpan grid9 3) t row9_1.data row9_2.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint9D4 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic9.plan (26*gridSpan grid9 4) t row9_2.data row9_2.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C5P128D4Details
end SourceFineClass15C5P128D4Details
open SourceFineClass15C5P128D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C5P128D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 128 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P128 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P129 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P130 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P131 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P132 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P133 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P134 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P135 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P136 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P137 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P138 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P139 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P140 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P141 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P142 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P143 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C5P128D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 128 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C7P32D4Details
end SourceFineClass15C7P32D4Details
open SourceFineClass15C7P32D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C7P32D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 32 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P32 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P33 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P34 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P35 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P36 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P37 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P38 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P39 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P40 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P41 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P42 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P43 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P44 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P45 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P46 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P47 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C7P32D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 32 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec9 : RegionSpec 1048576 where
  layout := bandLayout1048576
  width := 104
  phi := 6
  error := 245
  parameters := parameters9
  slope := fineSlope9
  budget := fun k => fineAllowance9 k+1
  offset := fineOffset9
  agrees := parameters9_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Long PrimePowerAP.LogShort

def tierError (D extra : ℚ) (small n : ℕ) :=
  if n=0 then D else D+extra*(min n small:ℕ)/(n:ℚ)

theorem tier_cost (D extra : ℚ) (small n : ℕ) :
    (n:ℚ)*tierError D extra small n=n*D+extra*(min n small:ℕ) := by
  by_cases z : n=0
  · simp [z,tierError]
  · have nz : (n:ℚ)≠0 := by exact_mod_cast z
    rw [tierError,ite_eq_right z]
    field_simp

namespace SourceTierAllowanceDetails
end SourceTierAllowanceDetails
open SourceTierAllowanceDetails

private theorem SourceTierAllowanceDetails.small_divisor_count {x cut small : ℕ}
    (size : ((Icc 2 (cut-1)).filter (fun d => d.Coprime wheel)).card ≤ small) :
    (smallDivisors cut x).card ≤ min (tailDivs x).card small := by
  apply le_min
  · apply card_le_card
    intro d hd
    obtain ⟨m,h,_⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨m,h⟩
  · apply le_trans _ size
    apply card_le_card
    intro d hd
    obtain ⟨m,h,cap⟩ := mem_filter.mp hd
    have e := mem_filter.mp m
    have dp := (mem_Icc.mp e.1).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e.2⟩

theorem tier_error_of_range {q w a x cut small : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ E D extra : ℚ}
    (hf : Rank.RankCorrect q w f) (hw : w∣wheel) (hW : wheel∣w^3) (hq : q∣wheel) (ha : a < q)
    (hc : a.Coprime q) (hu : x ≤ 10^12) (cp : 0 < cut) (den : Density.ErrorBound q wheel (ρ:ℝ) (E:ℝ))
    (size : ((Icc 2 (cut-1)).filter (fun d => d.Coprime wheel)).card ≤ small)
    (ed : E-D ≤ extra) (ep : 0 ≤ extra) (band : RankBand q (10^12/cut) f ρ D) :
    |(signedRank q a x f:ℚ)-rankModel q a x f ρ|≤
      (tailDivs x).card*tierError D extra small (bucketFor (x/10^9)-1) := by
  have full := rankBand_of_uniform (lim:=x) hf hw hW den
  have both := signedRank_tier hq ha hc hu cp band full
  rw [← tailCount_eq hu,tier_cost]
  refine both.trans (add_le_add le_rfl ?_)
  have count : ((smallDivisors cut x).card:ℚ) ≤ (min (tailDivs x).card small:ℕ) := by
    exact_mod_cast small_divisor_count size
  calc
    _ ≤ ((smallDivisors cut x).card:ℚ)*extra := mul_le_mul_of_nonneg_left ed (Nat.cast_nonneg _)
    _ ≤ (min (tailDivs x).card small:ℕ)*extra := mul_le_mul_of_nonneg_right count ep
    _ = _ := by ring

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D3T0 := savedNatural (cyclotomicPoint9D3 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D3T1 := savedNatural (cyclotomicPoint9D3 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D3T2 := savedNatural (cyclotomicPoint9D3 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D3T3 := savedNatural (cyclotomicPoint9D3 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D3T4 := savedNatural (cyclotomicPoint9D3 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D3T5 := savedNatural (cyclotomicPoint9D3 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D3T6 := savedNatural (cyclotomicPoint9D3 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D3T7 := savedNatural (cyclotomicPoint9D3 7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D4T0 := savedNatural (cyclotomicPoint9D4 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D4T1 := savedNatural (cyclotomicPoint9D4 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D4T2 := savedNatural (cyclotomicPoint9D4 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D4T3 := savedNatural (cyclotomicPoint9D4 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D4T4 := savedNatural (cyclotomicPoint9D4 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue9D4T5 := savedNatural (cyclotomicPoint9D4 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry9P0S0 : regionSpec9.fullGeometry 0 0 :=
  geo1048576_0_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry9P0S2 : regionSpec9.fullGeometry 0 2 :=
  geo1048576_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue9P1S1False : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 1 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec9.fullCover 1 1 false geo1048576_1_1 phaseRoom1048576 4 (by decide) (by decide)).property
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue9P1S1True : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 1 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec9.fullCover 1 1 true geo1048576_1_1 phaseRoom1048576 4 (by decide) (by decide)).property
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue9P2S1False : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 2 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec9.fullCover 2 1 false geo1048576_2_1 phaseRoom1048576 4 (by decide) (by decide)).property
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue9P2S1True : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 2 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec9.fullCover 2 1 true geo1048576_2_1 phaseRoom1048576 4 (by decide) (by decide)).property
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue9P3S1False : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 3 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec9.fullCover 3 1 false geo1048576_3_1 phaseRoom1048576 4 (by decide) (by decide)).property
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue9P3S1True : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 3 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec9.fullCover 3 1 true geo1048576_3_1 phaseRoom1048576 4 (by decide) (by decide)).property
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase9P0S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤341465)
    (value : {v : ℕ // v=(regionSpec9.evaluateLocal 0 2 u regionGeometry9P0S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec9.evaluateLocal 0 2 u regionGeometry9P0S2 d a h).withValue value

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
private noncomputable def lowerPiece : TargetPiece regionSpec9.width (regionSpec9.cell 0 2 false) 0 341465 :=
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
private noncomputable def upperPiece : TargetPiece regionSpec9.width (regionSpec9.cell 0 2 true) 0 341465 :=
  ((((((upper0).join (upper4096)).join ((upper8192).join ((upper12288).join (upper16384)))).join (((upper20480).join ((upper24576).join (upper28672))).join ((upper32768).join ((upper36864).join (upper40960))))).join ((((upper45056).join (upper49152)).join ((upper53248).join ((upper57344).join (upper61440)))).join (((upper65536).join ((upper69632).join (upper73728))).join ((upper77824).join ((upper81920).join (upper86016)))))).join (((((upper90112).join (upper94208)).join ((upper98304).join ((upper102400).join (upper106496)))).join (((upper110592).join ((upper114688).join (upper118784))).join ((upper122880).join ((upper126976).join (upper131072))))).join ((((upper135168).join ((upper139264).join (upper143360))).join ((upper147456).join ((upper151552).join (upper155648)))).join (((upper159744).join ((upper163840).join (upper167936))).join ((upper172032).join ((upper176128).join (upper180224))))))).join ((((((upper184320).join (upper188416)).join ((upper192512).join ((upper196608).join (upper200704)))).join (((upper204800).join ((upper208896).join (upper212992))).join ((upper217088).join ((upper221184).join (upper225280))))).join ((((upper229376).join (upper233472)).join ((upper237568).join ((upper241664).join (upper245760)))).join (((upper249856).join ((upper253952).join (upper258048))).join ((upper262144).join ((upper266240).join (upper270336)))))).join (((((upper274432).join (upper278528)).join ((upper282624).join ((upper286720).join (upper290816)))).join (((upper294912).join ((upper299008).join (upper303104))).join ((upper307200).join ((upper311296).join (upper315392))))).join ((((upper319488).join ((upper323584).join (upper327680))).join ((upper331776).join ((upper335872).join (upper339968)))).join (((upper340992).join ((upper341248).join (upper341376))).join ((upper341440).join ((upper341456).join (upper341464)))))))

end Phase9P0S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue9_0_2_false : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 0 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout1048576 phaseRoom1048576 _ _ _ (by decide) _ _ _ 0 2 false Phase9P0S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue9_0_2_true : {v : ℕ // v=phaseCover bandLayout1048576 104 6 245 fineSlope9 (fun k => fineAllowance9 k+1) fineOffset9 0 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout1048576 phaseRoom1048576 _ _ _ (by decide) _ _ _ 0 2 true Phase9P0S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

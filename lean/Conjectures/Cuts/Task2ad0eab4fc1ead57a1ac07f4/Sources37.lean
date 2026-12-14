import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources124
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources126
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources26
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources27
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources28
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources29
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources30
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources32
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources35
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources4
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources61

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.Boxes PrimePowerAP.Edges

def slope33 (k : ℕ) : ℕ := ⌊Bucket33.coefficient k*2^40⌋₊
def allowance33 (k : ℕ) : ℕ := 235+63*(k-1)+172*min (k-1) 2+⌈(k-1:ℕ)*density33⌉₊
def offset33 (upper : Bool) (k : ℕ) : ℤ :=
  if upper then ⌈Bucket33.offsetHigh k⌉+1 else ⌊Bucket33.offsetLow k⌋-1

namespace SourceBinBounds33Details
end SourceBinBounds33Details
open SourceBinBounds33Details

set_option maxRecDepth 50000 in
private noncomputable def SourceBinBounds33Details.parameters33Certificate : PLift (∀ k : Fin 157,
    (slope33 k.val:ℚ)/2^40=Bucket33.coefficient k.val ∧
    error33+((k.val-1:ℕ):ℚ)*(density33+tierError 63 172 2 (k.val-1)) ≤ allowance33 k.val) :=
  ⟨by
  decide +kernel⟩

private theorem SourceBinBounds33Details.parameters33 : ∀ k : Fin 157,
    (slope33 k.val:ℚ)/2^40=Bucket33.coefficient k.val ∧
    error33+((k.val-1:ℕ):ℚ)*(density33+tierError 63 172 2 (k.val-1)) ≤ allowance33 k.val := SourceBinBounds33Details.parameters33Certificate.down

set_option maxRecDepth 50000 in
private noncomputable def SourceBinBounds33Details.leading33Certificate : PLift (∀ b : Fin 1001, 0 < b.val →
    2^40*(allowance33 (bucketFor b.val)+1) ≤ slope33 (bucketFor b.val)*(b.val*10^9)) :=
  ⟨by
  decide +kernel⟩

private theorem SourceBinBounds33Details.leading33 : ∀ b : Fin 1001, 0 < b.val →
    2^40*(allowance33 (bucketFor b.val)+1) ≤ slope33 (bucketFor b.val)*(b.val*10^9) := SourceBinBounds33Details.leading33Certificate.down

theorem bin_leading33 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    2^40*(allowance33 (bucketFor (n/10^9))+1) ≤ slope33 (bucketFor (n/10^9))*n := by
  have low : 0 < n/10^9 := Nat.div_pos (by omega) (by decide)
  have high : n/10^9 ≤ 1000 := (Nat.div_le_div_right hu).trans (by decide)
  exact (leading33 ⟨n/10^9,by omega⟩ low).trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

theorem bin_model33 (rank : RankBand 33 (10^12/53) wheelStage33.count density33 63)
    {a n j : ℕ} (ha : a < 33) (hc : a.Coprime 33) (hn : 0 < n) (hu : n ≤ 10^12)
    (hj : logBin 262144 n=j) {b : Box} (hb : b=ShortInt.shortBox 262144 33 (10^9) a j) :
    let k := bucketFor (n/10^9)
    (modelLow 262144 b (affineEnd false 262144 j n ((slope33 k:ℚ)/2^40)
        (allowance33 k+1:ℕ) (offset33 false k)) 235 : ℝ) ≤ FiniteBand.psi 33 a n ∧
    FiniteBand.psi 33 a n ≤ (modelHigh 262144 j b (affineEnd true 262144 j n ((slope33 k:ℚ)/2^40)
        (allowance33 k+1:ℕ) (offset33 true k)) 235 : ℝ) := by
  intro k
  have small : n/10^9 ≤ 1000 := (Nat.div_le_div_right hu).trans (by decide)
  have key : k=divisorIndex (n/10^9) := bucketFor_eq small
  have cap := (divisor_rep ⟨n/10^9,by omega⟩).2.2
  change divisorIndex (n/10^9) ≤ 156 at cap
  obtain ⟨slope,budget⟩ := parameters33 ⟨k,by omega⟩
  obtain ⟨sl,su,fl,fu⟩ := Bucket33.lookup ha hc small
  rw [← key] at sl su fl fu
  have low := (Int.floor_le (Bucket33.offsetLow k)).trans fl
  have high := fu.trans (Int.le_ceil (Bucket33.offsetHigh k))
  obtain ⟨l,u⟩ := rounded_points_of_rank_error wheelStage33.correct (by decide) (by decide) (by decide)
    ha hc (by decide +kernel) uniform_density33 (by decide +kernel) (bin_rank33 rank ha hc hu) hn hu hj hb sl su low high budget
  have en : error33 ≤ 235 := by decide +kernel
  have lm {z : ℚ} : modelLow 262144 b z 235 ≤ modelLow 262144 b z error33 := by unfold modelLow; linarith
  have um {z : ℚ} : modelHigh 262144 j b z error33 ≤ modelHigh 262144 j b z 235 := by unfold modelHigh; linarith
  rw [show (slope33 k:ℚ)/2^40=Bucket33.coefficient k from slope]
  simp only [offset33,Bool.false_eq_true,ite_false,ite_true,Int.cast_sub,Int.cast_one,Int.cast_add,Nat.cast_add,Nat.cast_one]
  exact ⟨(Rat.cast_le.mpr lm).trans l,u.trans (Rat.cast_le.mpr um)⟩


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C4P1S1K2False :=
  binFromAdjacent9 savedRow9_2 (referenceScalar9 ⟨1,by decide⟩) (by decide) 4 0 1 0 1 262131 false (by decide) (by decide) (by decide) binMoment9C4P0S0K2False (savedNatural (adjacentSample9 savedRow9_2 4 1 1 (refinedLayout9.firstBin 0 0+4*262131) 262131 false binMoment9C4P0S0K2False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C4P1S1K2True :=
  binFromAdjacent9 savedRow9_2 (referenceScalar9 ⟨1,by decide⟩) (by decide) 4 0 1 0 1 262131 true (by decide) (by decide) (by decide) binMoment9C4P0S0K2True (savedNatural (adjacentSample9 savedRow9_2 4 1 1 (refinedLayout9.firstBin 0 0+4*262131) 262131 true binMoment9C4P0S0K2True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis1Certificate : PLift (∀ i j : Fin 20, expression 1 i.val j.val = coefficient 1 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis1 : ∀ i j : Fin 20, expression 1 i.val j.val = coefficient 1 i.val j.val := basis1Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis10Certificate : PLift (∀ i j : Fin 20, expression 10 i.val j.val = coefficient 10 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis10 : ∀ i j : Fin 20, expression 10 i.val j.val = coefficient 10 i.val j.val := basis10Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis13Certificate : PLift (∀ i j : Fin 20, expression 13 i.val j.val = coefficient 13 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis13 : ∀ i j : Fin 20, expression 13 i.val j.val = coefficient 13 i.val j.val := basis13Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis14Certificate : PLift (∀ i j : Fin 20, expression 14 i.val j.val = coefficient 14 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis14 : ∀ i j : Fin 20, expression 14 i.val j.val = coefficient 14 i.val j.val := basis14Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis15Certificate : PLift (∀ i j : Fin 20, expression 15 i.val j.val = coefficient 15 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis15 : ∀ i j : Fin 20, expression 15 i.val j.val = coefficient 15 i.val j.val := basis15Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis17Certificate : PLift (∀ i j : Fin 20, expression 17 i.val j.val = coefficient 17 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis17 : ∀ i j : Fin 20, expression 17 i.val j.val = coefficient 17 i.val j.val := basis17Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis18Certificate : PLift (∀ i j : Fin 20, expression 18 i.val j.val = coefficient 18 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis18 : ∀ i j : Fin 20, expression 18 i.val j.val = coefficient 18 i.val j.val := basis18Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis19Certificate : PLift (∀ i j : Fin 20, expression 19 i.val j.val = coefficient 19 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis19 : ∀ i j : Fin 20, expression 19 i.val j.val = coefficient 19 i.val j.val := basis19Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis4Certificate : PLift (∀ i j : Fin 20, expression 4 i.val j.val = coefficient 4 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis4 : ∀ i j : Fin 20, expression 4 i.val j.val = coefficient 4 i.val j.val := basis4Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis5Certificate : PLift (∀ i j : Fin 20, expression 5 i.val j.val = coefficient 5 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis5 : ∀ i j : Fin 20, expression 5 i.val j.val = coefficient 5 i.val j.val := basis5Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis6Certificate : PLift (∀ i j : Fin 20, expression 6 i.val j.val = coefficient 6 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis6 : ∀ i j : Fin 20, expression 6 i.val j.val = coefficient 6 i.val j.val := basis6Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C0Details
end SourcePackedColumn33C0Details
open SourcePackedColumn33C0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part0 := savedNatural (columnSegment33T0D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part1 := savedNatural (columnSegment33T512D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part2 := savedNatural (columnSegment33T1024D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part3 := savedNatural (columnSegment33T1536D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part4 := savedNatural (columnSegment33T2048D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part5 := savedNatural (columnSegment33T2560D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part6 := savedNatural (columnSegment33T3072D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part7 := savedNatural (columnSegment33T3584D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part8 := savedNatural (columnSegment33T4096D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part9 := savedNatural (columnSegment33T4608D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part10 := savedNatural (columnSegment33T5120D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part11 := savedNatural (columnSegment33T5632D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part12 := savedNatural (columnSegment33T6144D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part13 := savedNatural (columnSegment33T6656D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part14 := savedNatural (columnSegment33T7168D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part15 := savedNatural (columnSegment33T7680D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part16 := savedNatural (columnSegment33T8192D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part17 := savedNatural (columnSegment33T8704D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part18 := savedNatural (columnSegment33T9216D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part19 := savedNatural (columnSegment33T9728D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part20 := savedNatural (columnSegment33T10240D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part21 := savedNatural (columnSegment33T10752D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part22 := savedNatural (columnSegment33T11264D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part23 := savedNatural (columnSegment33T11776D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part24 := savedNatural (columnSegment33T12288D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part25 := savedNatural (columnSegment33T12800D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part26 := savedNatural (columnSegment33T13312D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part27 := savedNatural (columnSegment33T13824D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part28 := savedNatural (columnSegment33T14336D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part29 := savedNatural (columnSegment33T14848D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part30 := savedNatural (columnSegment33T15360D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part31 := savedNatural (columnSegment33T15872D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part32 := savedNatural (columnSegment33T16384D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.part33 := savedNatural (columnSegment33T16896D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.assembled : AtomColumn grid33 15 0 1 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C0Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A1 : AtomColumn grid33 15 0 1 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C13Details
end SourcePackedColumn33C13Details
open SourcePackedColumn33C13Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part0 := savedNatural (columnSegment33T0D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part1 := savedNatural (columnSegment33T512D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part2 := savedNatural (columnSegment33T1024D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part3 := savedNatural (columnSegment33T1536D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part4 := savedNatural (columnSegment33T2048D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part5 := savedNatural (columnSegment33T2560D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part6 := savedNatural (columnSegment33T3072D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part7 := savedNatural (columnSegment33T3584D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part8 := savedNatural (columnSegment33T4096D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part9 := savedNatural (columnSegment33T4608D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part10 := savedNatural (columnSegment33T5120D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part11 := savedNatural (columnSegment33T5632D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part12 := savedNatural (columnSegment33T6144D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part13 := savedNatural (columnSegment33T6656D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part14 := savedNatural (columnSegment33T7168D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part15 := savedNatural (columnSegment33T7680D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part16 := savedNatural (columnSegment33T8192D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part17 := savedNatural (columnSegment33T8704D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part18 := savedNatural (columnSegment33T9216D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part19 := savedNatural (columnSegment33T9728D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part20 := savedNatural (columnSegment33T10240D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part21 := savedNatural (columnSegment33T10752D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part22 := savedNatural (columnSegment33T11264D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part23 := savedNatural (columnSegment33T11776D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part24 := savedNatural (columnSegment33T12288D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part25 := savedNatural (columnSegment33T12800D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part26 := savedNatural (columnSegment33T13312D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part27 := savedNatural (columnSegment33T13824D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part28 := savedNatural (columnSegment33T14336D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part29 := savedNatural (columnSegment33T14848D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part30 := savedNatural (columnSegment33T15360D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part31 := savedNatural (columnSegment33T15872D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part32 := savedNatural (columnSegment33T16384D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.part33 := savedNatural (columnSegment33T16896D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.assembled : AtomColumn grid33 15 0 23 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C13Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A23 : AtomColumn grid33 15 0 23 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C15Details
end SourcePackedColumn33C15Details
open SourcePackedColumn33C15Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part0 := savedNatural (columnSegment33T0D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part1 := savedNatural (columnSegment33T512D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part2 := savedNatural (columnSegment33T1024D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part3 := savedNatural (columnSegment33T1536D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part4 := savedNatural (columnSegment33T2048D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part5 := savedNatural (columnSegment33T2560D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part6 := savedNatural (columnSegment33T3072D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part7 := savedNatural (columnSegment33T3584D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part8 := savedNatural (columnSegment33T4096D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part9 := savedNatural (columnSegment33T4608D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part10 := savedNatural (columnSegment33T5120D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part11 := savedNatural (columnSegment33T5632D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part12 := savedNatural (columnSegment33T6144D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part13 := savedNatural (columnSegment33T6656D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part14 := savedNatural (columnSegment33T7168D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part15 := savedNatural (columnSegment33T7680D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part16 := savedNatural (columnSegment33T8192D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part17 := savedNatural (columnSegment33T8704D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part18 := savedNatural (columnSegment33T9216D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part19 := savedNatural (columnSegment33T9728D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part20 := savedNatural (columnSegment33T10240D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part21 := savedNatural (columnSegment33T10752D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part22 := savedNatural (columnSegment33T11264D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part23 := savedNatural (columnSegment33T11776D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part24 := savedNatural (columnSegment33T12288D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part25 := savedNatural (columnSegment33T12800D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part26 := savedNatural (columnSegment33T13312D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part27 := savedNatural (columnSegment33T13824D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part28 := savedNatural (columnSegment33T14336D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part29 := savedNatural (columnSegment33T14848D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part30 := savedNatural (columnSegment33T15360D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part31 := savedNatural (columnSegment33T15872D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part32 := savedNatural (columnSegment33T16384D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.part33 := savedNatural (columnSegment33T16896D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.assembled : AtomColumn grid33 15 0 26 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C15Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A26 : AtomColumn grid33 15 0 26 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C16Details
end SourcePackedColumn33C16Details
open SourcePackedColumn33C16Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part0 := savedNatural (columnSegment33T0D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part1 := savedNatural (columnSegment33T512D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part2 := savedNatural (columnSegment33T1024D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part3 := savedNatural (columnSegment33T1536D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part4 := savedNatural (columnSegment33T2048D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part5 := savedNatural (columnSegment33T2560D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part6 := savedNatural (columnSegment33T3072D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part7 := savedNatural (columnSegment33T3584D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part8 := savedNatural (columnSegment33T4096D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part9 := savedNatural (columnSegment33T4608D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part10 := savedNatural (columnSegment33T5120D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part11 := savedNatural (columnSegment33T5632D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part12 := savedNatural (columnSegment33T6144D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part13 := savedNatural (columnSegment33T6656D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part14 := savedNatural (columnSegment33T7168D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part15 := savedNatural (columnSegment33T7680D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part16 := savedNatural (columnSegment33T8192D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part17 := savedNatural (columnSegment33T8704D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part18 := savedNatural (columnSegment33T9216D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part19 := savedNatural (columnSegment33T9728D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part20 := savedNatural (columnSegment33T10240D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part21 := savedNatural (columnSegment33T10752D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part22 := savedNatural (columnSegment33T11264D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part23 := savedNatural (columnSegment33T11776D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part24 := savedNatural (columnSegment33T12288D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part25 := savedNatural (columnSegment33T12800D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part26 := savedNatural (columnSegment33T13312D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part27 := savedNatural (columnSegment33T13824D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part28 := savedNatural (columnSegment33T14336D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part29 := savedNatural (columnSegment33T14848D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part30 := savedNatural (columnSegment33T15360D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part31 := savedNatural (columnSegment33T15872D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part32 := savedNatural (columnSegment33T16384D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.part33 := savedNatural (columnSegment33T16896D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.assembled : AtomColumn grid33 15 0 28 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C16Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A28 : AtomColumn grid33 15 0 28 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C2Details
end SourcePackedColumn33C2Details
open SourcePackedColumn33C2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part0 := savedNatural (columnSegment33T0D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part1 := savedNatural (columnSegment33T512D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part2 := savedNatural (columnSegment33T1024D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part3 := savedNatural (columnSegment33T1536D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part4 := savedNatural (columnSegment33T2048D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part5 := savedNatural (columnSegment33T2560D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part6 := savedNatural (columnSegment33T3072D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part7 := savedNatural (columnSegment33T3584D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part8 := savedNatural (columnSegment33T4096D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part9 := savedNatural (columnSegment33T4608D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part10 := savedNatural (columnSegment33T5120D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part11 := savedNatural (columnSegment33T5632D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part12 := savedNatural (columnSegment33T6144D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part13 := savedNatural (columnSegment33T6656D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part14 := savedNatural (columnSegment33T7168D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part15 := savedNatural (columnSegment33T7680D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part16 := savedNatural (columnSegment33T8192D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part17 := savedNatural (columnSegment33T8704D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part18 := savedNatural (columnSegment33T9216D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part19 := savedNatural (columnSegment33T9728D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part20 := savedNatural (columnSegment33T10240D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part21 := savedNatural (columnSegment33T10752D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part22 := savedNatural (columnSegment33T11264D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part23 := savedNatural (columnSegment33T11776D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part24 := savedNatural (columnSegment33T12288D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part25 := savedNatural (columnSegment33T12800D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part26 := savedNatural (columnSegment33T13312D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part27 := savedNatural (columnSegment33T13824D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part28 := savedNatural (columnSegment33T14336D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part29 := savedNatural (columnSegment33T14848D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part30 := savedNatural (columnSegment33T15360D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part31 := savedNatural (columnSegment33T15872D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part32 := savedNatural (columnSegment33T16384D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.part33 := savedNatural (columnSegment33T16896D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.assembled : AtomColumn grid33 15 0 4 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C2Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A4 : AtomColumn grid33 15 0 4 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C5Details
end SourcePackedColumn33C5Details
open SourcePackedColumn33C5Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part0 := savedNatural (columnSegment33T0D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part1 := savedNatural (columnSegment33T512D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part2 := savedNatural (columnSegment33T1024D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part3 := savedNatural (columnSegment33T1536D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part4 := savedNatural (columnSegment33T2048D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part5 := savedNatural (columnSegment33T2560D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part6 := savedNatural (columnSegment33T3072D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part7 := savedNatural (columnSegment33T3584D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part8 := savedNatural (columnSegment33T4096D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part9 := savedNatural (columnSegment33T4608D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part10 := savedNatural (columnSegment33T5120D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part11 := savedNatural (columnSegment33T5632D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part12 := savedNatural (columnSegment33T6144D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part13 := savedNatural (columnSegment33T6656D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part14 := savedNatural (columnSegment33T7168D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part15 := savedNatural (columnSegment33T7680D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part16 := savedNatural (columnSegment33T8192D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part17 := savedNatural (columnSegment33T8704D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part18 := savedNatural (columnSegment33T9216D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part19 := savedNatural (columnSegment33T9728D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part20 := savedNatural (columnSegment33T10240D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part21 := savedNatural (columnSegment33T10752D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part22 := savedNatural (columnSegment33T11264D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part23 := savedNatural (columnSegment33T11776D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part24 := savedNatural (columnSegment33T12288D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part25 := savedNatural (columnSegment33T12800D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part26 := savedNatural (columnSegment33T13312D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part27 := savedNatural (columnSegment33T13824D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part28 := savedNatural (columnSegment33T14336D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part29 := savedNatural (columnSegment33T14848D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part30 := savedNatural (columnSegment33T15360D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part31 := savedNatural (columnSegment33T15872D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part32 := savedNatural (columnSegment33T16384D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.part33 := savedNatural (columnSegment33T16896D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.assembled : AtomColumn grid33 15 0 8 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C5Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A8 : AtomColumn grid33 15 0 8 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C7Details
end SourcePackedColumn33C7Details
open SourcePackedColumn33C7Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part0 := savedNatural (columnSegment33T0D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part1 := savedNatural (columnSegment33T512D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part2 := savedNatural (columnSegment33T1024D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part3 := savedNatural (columnSegment33T1536D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part4 := savedNatural (columnSegment33T2048D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part5 := savedNatural (columnSegment33T2560D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part6 := savedNatural (columnSegment33T3072D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part7 := savedNatural (columnSegment33T3584D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part8 := savedNatural (columnSegment33T4096D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part9 := savedNatural (columnSegment33T4608D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part10 := savedNatural (columnSegment33T5120D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part11 := savedNatural (columnSegment33T5632D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part12 := savedNatural (columnSegment33T6144D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part13 := savedNatural (columnSegment33T6656D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part14 := savedNatural (columnSegment33T7168D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part15 := savedNatural (columnSegment33T7680D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part16 := savedNatural (columnSegment33T8192D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part17 := savedNatural (columnSegment33T8704D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part18 := savedNatural (columnSegment33T9216D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part19 := savedNatural (columnSegment33T9728D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part20 := savedNatural (columnSegment33T10240D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part21 := savedNatural (columnSegment33T10752D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part22 := savedNatural (columnSegment33T11264D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part23 := savedNatural (columnSegment33T11776D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part24 := savedNatural (columnSegment33T12288D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part25 := savedNatural (columnSegment33T12800D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part26 := savedNatural (columnSegment33T13312D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part27 := savedNatural (columnSegment33T13824D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part28 := savedNatural (columnSegment33T14336D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part29 := savedNatural (columnSegment33T14848D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part30 := savedNatural (columnSegment33T15360D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part31 := savedNatural (columnSegment33T15872D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part32 := savedNatural (columnSegment33T16384D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.part33 := savedNatural (columnSegment33T16896D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.assembled : AtomColumn grid33 15 0 13 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C7Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A13 : AtomColumn grid33 15 0 13 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase51P1S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤85363)
    (value : {v : ℕ // v=(regionSpec51.evaluateLocal 1 2 u regionGeometry51P1S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec51.evaluateLocal 1 2 u regionGeometry51P1S2 d a h).withValue value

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
private noncomputable def lower81920 := store false 81920 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower83968 := store false 83968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower84992 := store false 84992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85248 := store false 85248 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85312 := store false 85312 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85344 := store false 85344 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85360 := store false 85360 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower85362 := store false 85362 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec51.width (regionSpec51.cell 1 2 false) 0 85363 :=
  ((((lower0).join ((lower4096).join (lower8192))).join (((lower12288).join (lower16384)).join ((lower20480).join (lower24576)))).join (((lower28672).join ((lower32768).join (lower36864))).join (((lower40960).join (lower45056)).join ((lower49152).join (lower53248))))).join ((((lower57344).join ((lower61440).join (lower65536))).join (((lower69632).join (lower73728)).join ((lower77824).join (lower81920)))).join (((lower83968).join ((lower84992).join (lower85248))).join (((lower85312).join (lower85344)).join ((lower85360).join (lower85362)))))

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
private noncomputable def upper81920 := store true 81920 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper83968 := store true 83968 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper84992 := store true 84992 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85248 := store true 85248 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85312 := store true 85312 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85344 := store true 85344 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85360 := store true 85360 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper85362 := store true 85362 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec51.width (regionSpec51.cell 1 2 true) 0 85363 :=
  ((((upper0).join ((upper4096).join (upper8192))).join (((upper12288).join (upper16384)).join ((upper20480).join (upper24576)))).join (((upper28672).join ((upper32768).join (upper36864))).join (((upper40960).join (upper45056)).join ((upper49152).join (upper53248))))).join ((((upper57344).join ((upper61440).join (upper65536))).join (((upper69632).join (upper73728)).join ((upper77824).join (upper81920)))).join (((upper83968).join ((upper84992).join (upper85248))).join (((upper85312).join (upper85344)).join ((upper85360).join (upper85362)))))

end Phase51P1S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue51_1_2_false : {v : ℕ // v=phaseCover bandLayout262144 104 32 217 uniformTable51.slope uniformTable51.budget uniformTable51.offset 1 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 2 false Phase51P1S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue51_1_2_true : {v : ℕ // v=phaseCover bandLayout262144 104 32 217 uniformTable51.slope uniformTable51.budget uniformTable51.offset 1 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 2 true Phase51P1S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry9P3S0 : regionSpec9.fullGeometry 3 0 :=
  geo1048576_3_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def parameters33 : IntegerParameters := ⟨0x4006b079b7a34006b079ad7e286b0000c73a0c194006a4f6102f4006a4f603e1282c0000c7b4207c4006997311a24006997305c327ed0000c82ef21640068df0f9db40068df0ece827ae0000c8aac3934006826f8fcc4006826f826a276f0000c92757b8400676eed372400676eec70927300000c9a4b0f040066b6e8c9d40066b6e803526f10000ca228ee440065fefe2bd40065fefd6a726b20000caa2463240065471ec2b40065471e09f26730000cb22cca8400648f4aa0a400648f49f5b26340000cba424e840063d77deb140063d77d5c325f50000cc260a83400631fc0731400631fbfec525b60000cca90e7b400626816280400626815a6725770000cd2d7f6840061b07b68d40061b07ae0525380000cdb31a1240060f8e86df40060f8e7e8f24f90000ce394b9440060417cedb40060417c69424ba0000cec283ae4005f8a197c84005f8a18f66247b0000cf4c5aea4005ed2ba06f4005ed2b9783243c0000cfd682424005e1b62a5d4005e1b61f8323fc0000d0614ae94005d6427b424005d642714323bd0000d0ee53ed4005cacf4f964005cacf4718237e0000d17c05114005bf5c67714005bf5c5d91233f0000d20a0adc4005b3ea037c4005b3e9f8bf23000000d298bb264005a87972c74005a87969f922c10000d329ccf740059d0a37ee40059d0a2e5a22820000d3bc9ec44005919b40c24005919b37ef22430000d44fcb764005862cd2e14005862cca2922040000d4e3af4740057abeaa6140057abea13c21c50000d577ef5240056f51dc8740056f51d37d21860000d60e0355400563e55528400563e54c2521470000d6a476534005587a75d94005587a6bc421080000d73d2d3740054d10fc0840054d10f11820c90000d7d7d4dd400541a97df7400541a97426208a0000d87549924005364292ce4005364289e7204b0000d9138ff140052adcd17340052adcc871200c0000d9b3804340051f77a4e840051f779b941fcd0000da5448ef4005141359ba40051413508b1f8e0000daf65a74400508b03df0400508b034e51f4f0000db9a2ab24004fd4dbab24004fd4db2a61f100000dc3eddee4004f1ec1f664004f1ec17371ed10000dce4ea4a4004e68b6bd14004e68b63a21e920000dd8c557a4004db2bf2df4004db2bebc11e530000de359d8a4004cfce069f4004cfcdffee1e140000dee148d44004c4715c164004c471550e1dd50000df8ee9a84004b91649144004b91640e91d960000e03f0dbd4004adbc7fae4004adbc76901d570000e0f141fc4004a263b0a64004a263a6411d180000e1a50a8c4004970b87a34004970b7ef21cd90000e259e4a840048bb55e0a40048bb555101c9a0000e31207474004805f8ae24004805f81cd1c5b0000e3cab8f64004750aba644004750ab1a11c1c0000e4851d15400469b6eeda400469b6e73e1bdd0000e5413bb440045e63d36040045e63cb7a1b9e0000e5fe85ea400453110f374004531108441b5f0000e6bc6751400447c00a3e400447c002fa1b200000e77d4b1440043c71247840043c711e1f1ae10000e841ec1f400431229bd04004312293111aa20000e9073054400425d4caab400425d4c12e1a630000e9cdbe1040041a880fdb40041a8806e11a240000ea96423c40040f3c6f4840040f3c657519e50000eb60c6e0400403f12cda400403f1230719a60000ec2bf89f4003f8a707644003f8a6fe5019670000ecf938ae4003ed5e02534003ed5df9ae19280000edc891d24003e216e3fc4003e216dab618e90000ee9b82e94003d6d0edaa4003d6d0e53c18aa0000ef70ab6f4003cb8b5bb94003cb8b52c5186b0000f04693c44003c046f5ab4003c046ec66182c0000f11ec3b04003b503be664003b503b69d17ed0000f1f947c74003a9c289cb4003a9c280f317ae0000f2d7ca8940039e828cb140039e82841b176f0000f3b8c50a400393464f5a40039346473f17300000f4a17dc54003880a7e7b4003880a768216f10000f58b1b3340037cd1406140037cd1398b16b20000f67a3a94400371995450400371994cf316730000f76c3429400366624a324003666242b916340000f8601e4d40035b2d09f940035b2d019915f50000f95801d540034ff8b17540034ff8a99b15b60000fa51ee96400344c62d7c400344c6264415770000fb5007ea40033996797240033996725615380000fc54a8bf40032e67b99b40032e67b25814f90000fd5b8a004003233973b4400323396d0314ba0000fe638f384003180c25154003180c1dae147b0000ff6de40640030ce0cb0940030ce0c301143c0001007cf7a2400301b6ed65400301b6e61913fd0001018fb7234002f68e105e4002f68e0b6213be000102a4f7834002eb66ba9a4002eb66b567137f000103be0f644002e03fe79b4002e03fe2b81340000104d875324002d51bae5f4002d51ba85a1301000105f990304002c9f7fbe94002c9f7f5fa12c20001071c0c754002bed6f71e4002bed6f05a128300010845a2ec4002b3b820f94002b3b819eb124400010975293d4002a89a67574002a89a5e4f120500010aa7be7340029d7eeda840029d7ee52511c600010be0a1c0400292652d1b40029265242e118700010d1e6bdf4002874c95094002874c8d0b114800010e5f909c40027c35c08f40027c35ba8c110900010fa5dfcf40027120b9b840027120b38010ca000110f184b44002660e22ee4002660e1c31108b000112448d8a40025afd6a1440025afd62b7104c0001139d599c40024fedf33e40024fedeb04100d000114fa1959400244df1ef6400244df175b0fce00011658dbaa400239d38899400239d380af0f8f000117c2068140022ec9ef6d40022ec9e79e0f5000011931bd55400223c51ea5400223c516020f1100011ab1b189400218c1b4b0400218c1ac920ed200011c368ddf40020dbf00a240020dbef9840e9300011dbdea63400202bdbca2400202bdb54e0e5400011f4a604a4001f7c1a2d24001f7c19a910e15000120e9c7bb4001ecc9617f4001ecc9574a0dd600012297dce44001e1d1e8d94001e1d1de3b0d970001244901b14001d6dc064a4001d6dbfb290d580001260067b74001cbe88f7d4001cbe885490d19000127c188344001c0f5eb384001c0f5e16d0cda00012985ff894001b605c5fd4001b605bcb60c9b00012b54c9684001ab182e994001ab1825fe0c5c00012d2e61354001a02d35614001a02d2c000c1d00012f134b2b40019546bcc140019546b32c0bde0001310c541540018a61301440018a6125e20b9f0001330996ea40017f7e72e440017f7e69b80b6000013513f6ef4001749da0884001749d97de0b210001372776d0400169bdc75e400169bdbdca0ae20001393fa57e40015edfe47d40015edfdcd90aa300013b6172494001540822ca400154081a660a6400013da2498340014936dcac40014936d4620a2500014005e98840013e66b41940013e66abc909e60001426fbf2940013398d12740013398c8d709a7000144e662d4400128cc14e6400128cc0d7f096800014763a10340011e054d3040011e054531092900014a0414214001133fc05d4001133fb7dd08ea00014cac0aae4001087df9524001087df23b08ab00014f6b965c4000fdc01a064000fdc013c7086c0001524468f94000f304ea154000f304e45b082d0001552f1e344000e84de0d44000e84ddbdb07ee000158365cce4000dd9b295e4000dd9b22ee07af00015b5c69564000d2e9eadd4000d2e9e41f077000015e8d47a64000c8405c744000c840565e0731000161f8ea714000bd9868824000bd98636c06f20001657155b04000b2f56a964000b2f5657b06b30001691271d04000a855db8f4000a855d6b3067400016cd0d15840009dc33a6f40009dc33513063500017105ed6b4000933495ee40009334917705f6000175629065400088a7fe88400088a7fae505b7000179d4128840007e1f9f8640007e1f9b32057800017e71c17c400073996bc240007399676e053900018326d6c240006917afb240006917ad1604fa0001880d9dbb40005e9f7bf040005e9f794004bb00018d652eae4000542f02b24000542eff76047c0001931f9bd8400049c4009e400049c3fd3a043d0001992448dd40003f61bd8840003f61b9f003fe00019fa79763400035028d794000350289fb03bf0001a659dd4f40002aa9c91640002aa9c4f203800001ad727b774000205b67004000205b629203410001b53dc8a840001610b54d40001610b13203020001bd4cb90040000bd1e30b40000bd1deb702c30001c64533a7400001a05ce7400001a0598901d80001d062d9313ffff778af363ffff778ad1800ec0001db7164764000000000013fffffffffff00ec000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def parameters33_correctCertificate : PLift (parameters33.Agrees slope33 (fun k => allowance33 k+1) offset33) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem parameters33_correct : parameters33.Agrees slope33 (fun k => allowance33 k+1) offset33 := parameters33_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def plan : GroupProduct residueMap33 where
  points := 32
  denominator := 2880
  positive := by decide
  evaluate := evaluate
  recover := recover
  basis c := by
    change Fin 20 at c
    fin_cases c
    · exact basis0
    · exact basis1
    · exact basis2
    · exact basis3
    · exact basis4
    · exact basis5
    · exact basis6
    · exact basis7
    · exact basis8
    · exact basis9
    · exact basis10
    · exact basis11
    · exact basis12
    · exact basis13
    · exact basis14
    · exact basis15
    · exact basis16
    · exact basis17
    · exact basis18
    · exact basis19

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourceSortedRow33D1Details
end SourceSortedRow33D1Details
open SourceSortedRow33D1Details

private noncomputable def SourceSortedRow33D1Details.columns : (a : ℕ) → Option (AtomColumn grid33 15 0 a)
  | 1 => some compactColumn33A1
  | 2 => some compactColumn33A2
  | 4 => some compactColumn33A4
  | 5 => some compactColumn33A5
  | 7 => some compactColumn33A7
  | 8 => some compactColumn33A8
  | 10 => some compactColumn33A10
  | 13 => some compactColumn33A13
  | 14 => some compactColumn33A14
  | 16 => some compactColumn33A16
  | 17 => some compactColumn33A17
  | 19 => some compactColumn33A19
  | 20 => some compactColumn33A20
  | 23 => some compactColumn33A23
  | 25 => some compactColumn33A25
  | 26 => some compactColumn33A26
  | 28 => some compactColumn33A28
  | 29 => some compactColumn33A29
  | 31 => some compactColumn33A31
  | 32 => some compactColumn33A32
  | _ => none

noncomputable def row33_1 : GridRow grid33 1 :=
  initialFromSource grid33 (sourceFromColumns columnSegment33T0D15 columns) (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec33 : RegionSpec 262144 where
  layout := bandLayout262144
  width := 100
  phi := 20
  error := 235
  parameters := parameters33
  slope := slope33
  budget := fun k => allowance33 k+1
  offset := offset33
  agrees := parameters33_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint33D2 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic33.plan (26*gridSpan grid33 2) t row33_1.data row33_1.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry33P0S0 : regionSpec33.fullGeometry 0 0 :=
  RegionSpec.atZero columns262144P0S0T0N65528

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry33P0S2 : regionSpec33.fullGeometry 0 2 :=
  geo262144_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry33P1S0 : regionSpec33.fullGeometry 1 0 :=
  geo262144_1_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry33P1S2 : regionSpec33.fullGeometry 1 2 :=
  geo262144_1_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry33P2S0 : regionSpec33.fullGeometry 2 0 :=
  geo262144_2_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry33P2S2 : regionSpec33.fullGeometry 2 2 :=
  geo262144_2_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry33P3S0 : regionSpec33.fullGeometry 3 0 :=
  geo262144_3_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry33P3S2 : regionSpec33.fullGeometry 3 2 :=
  geo262144_3_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T0 := savedNatural (cyclotomicPoint33D2 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T1 := savedNatural (cyclotomicPoint33D2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T2 := savedNatural (cyclotomicPoint33D2 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T12 := savedNatural (cyclotomicPoint33D2 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T13 := savedNatural (cyclotomicPoint33D2 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T14 := savedNatural (cyclotomicPoint33D2 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T15 := savedNatural (cyclotomicPoint33D2 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T16 := savedNatural (cyclotomicPoint33D2 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T17 := savedNatural (cyclotomicPoint33D2 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T18 := savedNatural (cyclotomicPoint33D2 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T19 := savedNatural (cyclotomicPoint33D2 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T20 := savedNatural (cyclotomicPoint33D2 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T21 := savedNatural (cyclotomicPoint33D2 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T22 := savedNatural (cyclotomicPoint33D2 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T23 := savedNatural (cyclotomicPoint33D2 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T24 := savedNatural (cyclotomicPoint33D2 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T25 := savedNatural (cyclotomicPoint33D2 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T26 := savedNatural (cyclotomicPoint33D2 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T27 := savedNatural (cyclotomicPoint33D2 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T28 := savedNatural (cyclotomicPoint33D2 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T29 := savedNatural (cyclotomicPoint33D2 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T3 := savedNatural (cyclotomicPoint33D2 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T4 := savedNatural (cyclotomicPoint33D2 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T5 := savedNatural (cyclotomicPoint33D2 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T30 := savedNatural (cyclotomicPoint33D2 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T31 := savedNatural (cyclotomicPoint33D2 31)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T6 := savedNatural (cyclotomicPoint33D2 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T7 := savedNatural (cyclotomicPoint33D2 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T8 := savedNatural (cyclotomicPoint33D2 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T9 := savedNatural (cyclotomicPoint33D2 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T10 := savedNatural (cyclotomicPoint33D2 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue33D2T11 := savedNatural (cyclotomicPoint33D2 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock33P0S2G1Details
end SourceIntervalBlock33P0S2G1Details
open SourceIntervalBlock33P0S2G1Details

private noncomputable def SourceIntervalBlock33P0S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec33.evaluateLocal 0 2 u regionGeometry33P0S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P0S2G1False : TargetPiece regionSpec33.width (regionSpec33.cell 0 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P0S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P0S2G1True : TargetPiece regionSpec33.width (regionSpec33.cell 0 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock33P1S2G1Details
end SourceIntervalBlock33P1S2G1Details
open SourceIntervalBlock33P1S2G1Details

private noncomputable def SourceIntervalBlock33P1S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec33.evaluateLocal 1 2 u regionGeometry33P1S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P1S2G1False : TargetPiece regionSpec33.width (regionSpec33.cell 1 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P1S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P1S2G1True : TargetPiece regionSpec33.width (regionSpec33.cell 1 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock33P2S2G1Details
end SourceIntervalBlock33P2S2G1Details
open SourceIntervalBlock33P2S2G1Details

private noncomputable def SourceIntervalBlock33P2S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec33.evaluateLocal 2 2 u regionGeometry33P2S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P2S2G1False : TargetPiece regionSpec33.width (regionSpec33.cell 2 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P2S2G1True : TargetPiece regionSpec33.width (regionSpec33.cell 2 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock33P2S2G2Details
end SourceIntervalBlock33P2S2G2Details
open SourceIntervalBlock33P2S2G2Details

private noncomputable def SourceIntervalBlock33P2S2G2Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec33.evaluateLocal 2 2 u regionGeometry33P2S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partFalse0 := (block false 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partFalse1 := (block false 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partFalse2 := (block false 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partFalse3 := (block false 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partFalse4 := (block false 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partFalse5 := (block false 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partFalse6 := (block false 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partFalse7 := (block false 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P2S2G2False : TargetPiece regionSpec33.width (regionSpec33.cell 2 2 false) 65536 19776 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partTrue0 := (block true 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partTrue1 := (block true 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partTrue2 := (block true 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partTrue3 := (block true 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partTrue4 := (block true 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partTrue5 := (block true 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partTrue6 := (block true 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P2S2G2Details.partTrue7 := (block true 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P2S2G2True : TargetPiece regionSpec33.width (regionSpec33.cell 2 2 true) 65536 19776 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock33P3S2G0Details
end SourceIntervalBlock33P3S2G0Details
open SourceIntervalBlock33P3S2G0Details

private noncomputable def SourceIntervalBlock33P3S2G0Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec33.evaluateLocal 3 2 u regionGeometry33P3S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partFalse0 := (block false 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partFalse1 := (block false 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partFalse2 := (block false 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partFalse3 := (block false 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partFalse4 := (block false 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partFalse5 := (block false 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partFalse6 := (block false 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partFalse7 := (block false 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P3S2G0False : TargetPiece regionSpec33.width (regionSpec33.cell 3 2 false) 0 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partTrue0 := (block true 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partTrue1 := (block true 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partTrue2 := (block true 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partTrue3 := (block true 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partTrue4 := (block true 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partTrue5 := (block true 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partTrue6 := (block true 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G0Details.partTrue7 := (block true 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P3S2G0True : TargetPiece regionSpec33.width (regionSpec33.cell 3 2 true) 0 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock33P3S2G1Details
end SourceIntervalBlock33P3S2G1Details
open SourceIntervalBlock33P3S2G1Details

private noncomputable def SourceIntervalBlock33P3S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec33.evaluateLocal 3 2 u regionGeometry33P3S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P3S2G1False : TargetPiece regionSpec33.width (regionSpec33.cell 3 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P3S2G1True : TargetPiece regionSpec33.width (regionSpec33.cell 3 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock33P3S2G2Details
end SourceIntervalBlock33P3S2G2Details
open SourceIntervalBlock33P3S2G2Details

private noncomputable def SourceIntervalBlock33P3S2G2Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec33.evaluateLocal 3 2 u regionGeometry33P3S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partFalse0 := (block false 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partFalse1 := (block false 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partFalse2 := (block false 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partFalse3 := (block false 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partFalse4 := (block false 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partFalse5 := (block false 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partFalse6 := (block false 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partFalse7 := (block false 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P3S2G2False : TargetPiece regionSpec33.width (regionSpec33.cell 3 2 false) 65536 19776 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partTrue0 := (block true 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partTrue1 := (block true 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partTrue2 := (block true 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partTrue3 := (block true 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partTrue4 := (block true 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partTrue5 := (block true 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partTrue6 := (block true 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock33P3S2G2Details.partTrue7 := (block true 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock33P3S2G2True : TargetPiece regionSpec33.width (regionSpec33.cell 3 2 true) 65536 19776 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples33D2 : ℕ → ℕ
  | 0 => cyclotomicValue33D2T0.val
  | 1 => cyclotomicValue33D2T1.val
  | 2 => cyclotomicValue33D2T2.val
  | 3 => cyclotomicValue33D2T3.val
  | 4 => cyclotomicValue33D2T4.val
  | 5 => cyclotomicValue33D2T5.val
  | 6 => cyclotomicValue33D2T6.val
  | 7 => cyclotomicValue33D2T7.val
  | 8 => cyclotomicValue33D2T8.val
  | 9 => cyclotomicValue33D2T9.val
  | 10 => cyclotomicValue33D2T10.val
  | 11 => cyclotomicValue33D2T11.val
  | 12 => cyclotomicValue33D2T12.val
  | 13 => cyclotomicValue33D2T13.val
  | 14 => cyclotomicValue33D2T14.val
  | 15 => cyclotomicValue33D2T15.val
  | 16 => cyclotomicValue33D2T16.val
  | 17 => cyclotomicValue33D2T17.val
  | 18 => cyclotomicValue33D2T18.val
  | 19 => cyclotomicValue33D2T19.val
  | 20 => cyclotomicValue33D2T20.val
  | 21 => cyclotomicValue33D2T21.val
  | 22 => cyclotomicValue33D2T22.val
  | 23 => cyclotomicValue33D2T23.val
  | 24 => cyclotomicValue33D2T24.val
  | 25 => cyclotomicValue33D2T25.val
  | 26 => cyclotomicValue33D2T26.val
  | 27 => cyclotomicValue33D2T27.val
  | 28 => cyclotomicValue33D2T28.val
  | 29 => cyclotomicValue33D2T29.val
  | 30 => cyclotomicValue33D2T30.val
  | 31 => cyclotomicValue33D2T31.val
  | _ => 0

private theorem storedPoints33D2 : ∀ t : Fin 32, cyclotomicSamples33D2 t.val = cyclotomicPoint33D2 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue33D2T0.property
    | ⟨1, _⟩ => cyclotomicValue33D2T1.property
    | ⟨2, _⟩ => cyclotomicValue33D2T2.property
    | ⟨3, _⟩ => cyclotomicValue33D2T3.property
    | ⟨4, _⟩ => cyclotomicValue33D2T4.property
    | ⟨5, _⟩ => cyclotomicValue33D2T5.property
    | ⟨6, _⟩ => cyclotomicValue33D2T6.property
    | ⟨7, _⟩ => cyclotomicValue33D2T7.property
    | ⟨8, _⟩ => cyclotomicValue33D2T8.property
    | ⟨9, _⟩ => cyclotomicValue33D2T9.property
    | ⟨10, _⟩ => cyclotomicValue33D2T10.property
    | ⟨11, _⟩ => cyclotomicValue33D2T11.property
    | ⟨12, _⟩ => cyclotomicValue33D2T12.property
    | ⟨13, _⟩ => cyclotomicValue33D2T13.property
    | ⟨14, _⟩ => cyclotomicValue33D2T14.property
    | ⟨15, _⟩ => cyclotomicValue33D2T15.property
    | ⟨16, _⟩ => cyclotomicValue33D2T16.property
    | ⟨17, _⟩ => cyclotomicValue33D2T17.property
    | ⟨18, _⟩ => cyclotomicValue33D2T18.property
    | ⟨19, _⟩ => cyclotomicValue33D2T19.property
    | ⟨20, _⟩ => cyclotomicValue33D2T20.property
    | ⟨21, _⟩ => cyclotomicValue33D2T21.property
    | ⟨22, _⟩ => cyclotomicValue33D2T22.property
    | ⟨23, _⟩ => cyclotomicValue33D2T23.property
    | ⟨24, _⟩ => cyclotomicValue33D2T24.property
    | ⟨25, _⟩ => cyclotomicValue33D2T25.property
    | ⟨26, _⟩ => cyclotomicValue33D2T26.property
    | ⟨27, _⟩ => cyclotomicValue33D2T27.property
    | ⟨28, _⟩ => cyclotomicValue33D2T28.property
    | ⟨29, _⟩ => cyclotomicValue33D2T29.property
    | ⟨30, _⟩ => cyclotomicValue33D2T30.property
    | ⟨31, _⟩ => cyclotomicValue33D2T31.property
    | ⟨k+32, hk⟩ => False.elim (by change k+32 < 32 at hk; omega)

noncomputable def cyclotomicProduct33D2 : GridRow grid33 2 :=
  GroupProduct.signedRow (grid:=grid33) (a:=1) (b:=1) Cyclotomic33.plan row33_1 row33_1 true (fun _ => rfl) cyclotomicSamples33D2 (fun t ht => storedPoints33D2 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C0 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 0 cyclotomicSamples33D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C1 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 1 cyclotomicSamples33D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C2 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 2 cyclotomicSamples33D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C18 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 18 cyclotomicSamples33D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C19 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 19 cyclotomicSamples33D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C6 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 6 cyclotomicSamples33D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C7 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 7 cyclotomicSamples33D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C8 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 8 cyclotomicSamples33D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C9 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 9 cyclotomicSamples33D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C10 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 10 cyclotomicSamples33D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn33D2C11 := savedNatural (GroupProduct.signedResult Cyclotomic33.plan (26*gridSpan grid33 2) 11 cyclotomicSamples33D2)

end Goldbach.SmallCompositeAP.SortedRows
end

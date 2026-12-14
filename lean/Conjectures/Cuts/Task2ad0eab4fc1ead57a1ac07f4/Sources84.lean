import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources127
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources14
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources28
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources45
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources46
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources60
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources75
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources79

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C0P3S1K7False := savedNatural (binSample9 savedRow9_7 0 3 1 false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C0P3S1K7True := savedNatural (binSample9 savedRow9_7 0 3 1 true)


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C3P3S0K4False :=
  binFromAdjacent9 savedRow9_4 (referenceScalar9 ⟨3,by decide⟩) (by decide) 3 0 3 0 0 0 false (by decide) (by decide) (by decide) binMoment9C3P0S0K4False (savedNatural (adjacentSample9 savedRow9_4 3 3 0 (refinedLayout9.firstBin 0 0+4*0) 0 false binMoment9C3P0S0K4False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C3P3S0K4True :=
  binFromAdjacent9 savedRow9_4 (referenceScalar9 ⟨3,by decide⟩) (by decide) 3 0 3 0 0 0 true (by decide) (by decide) (by decide) binMoment9C3P0S0K4True (savedNatural (adjacentSample9 savedRow9_4 3 3 0 (refinedLayout9.firstBin 0 0+4*0) 0 true binMoment9C3P0S0K4True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P1S0K3False :=
  binFromAdjacent9 savedRow9_3 (referenceScalar9 ⟨2,by decide⟩) (by decide) 5 0 1 0 0 0 false (by decide) (by decide) (by decide) binMoment9C5P0S0K3False (savedNatural (adjacentSample9 savedRow9_3 5 1 0 (refinedLayout9.firstBin 0 0+4*0) 0 false binMoment9C5P0S0K3False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P1S0K3True :=
  binFromAdjacent9 savedRow9_3 (referenceScalar9 ⟨2,by decide⟩) (by decide) 5 0 1 0 0 0 true (by decide) (by decide) (by decide) binMoment9C5P0S0K3True (savedNatural (adjacentSample9 savedRow9_3 5 1 0 (refinedLayout9.firstBin 0 0+4*0) 0 true binMoment9C5P0S0K3True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis11Certificate : PLift (∀ i j : Fin 24, expression 11 i.val j.val = coefficient 11 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis11 : ∀ i j : Fin 24, expression 11 i.val j.val = coefficient 11 i.val j.val := basis11Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis2Certificate : PLift (∀ i j : Fin 24, expression 2 i.val j.val = coefficient 2 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis2 : ∀ i j : Fin 24, expression 2 i.val j.val = coefficient 2 i.val j.val := basis2Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis21Certificate : PLift (∀ i j : Fin 24, expression 21 i.val j.val = coefficient 21 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis21 : ∀ i j : Fin 24, expression 21 i.val j.val = coefficient 21 i.val j.val := basis21Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis7Certificate : PLift (∀ i j : Fin 24, expression 7 i.val j.val = coefficient 7 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis7 : ∀ i j : Fin 24, expression 7 i.val j.val = coefficient 7 i.val j.val := basis7Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C0 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 0 cyclotomicSamples27D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C1 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 1 cyclotomicSamples27D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C2 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 2 cyclotomicSamples27D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C15 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 15 cyclotomicSamples27D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C16 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 16 cyclotomicSamples27D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C17 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 17 cyclotomicSamples27D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C3 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 3 cyclotomicSamples27D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C4 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 4 cyclotomicSamples27D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C5 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 5 cyclotomicSamples27D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C6 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 6 cyclotomicSamples27D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C7 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 7 cyclotomicSamples27D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D3C8 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 3) 8 cyclotomicSamples27D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D4T6 := savedNatural (cyclotomicPoint27D4 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D4T7 := savedNatural (cyclotomicPoint27D4 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D4T8 := savedNatural (cyclotomicPoint27D4 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D4T9 := savedNatural (cyclotomicPoint27D4 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D4T10 := savedNatural (cyclotomicPoint27D4 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D4T11 := savedNatural (cyclotomicPoint27D4 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

def SmallBand (q : ℕ) : Prop :=
  ∀ {a n : ℕ}, a < q → a.Coprime q → 10^11 ≤ n → n ≤ 10^12 →
    |FiniteBand.psi q a n-(n:ℝ)/q.totient| ≤ 4*Real.sqrt n

namespace SourceFrozenReductionDetails
end SourceFrozenReductionDetails
open SourceFrozenReductionDetails

private theorem SourceFrozenReductionDetails.moduli {q : ℕ} (lo : 3 ≤ q) (hi : q ≤ 52) (odd : Odd q) (comp : ¬q.Prime) :
    q=9 ∨ q=15 ∨ q=21 ∨ q=25 ∨ q=27 ∨ q=33 ∨ q=35 ∨ q=39 ∨ q=45 ∨ q=49 ∨ q=51 := by
  have table : ∀ k : Fin 53, 3 ≤ k.val → k.val % 2=1 → ¬k.val.Prime →
      k.val=9 ∨ k.val=15 ∨ k.val=21 ∨ k.val=25 ∨ k.val=27 ∨ k.val=33 ∨ k.val=35 ∨ k.val=39 ∨ k.val=45 ∨ k.val=49 ∨ k.val=51 := by decide +kernel
  obtain ⟨r,parity⟩ := odd
  exact table ⟨q,by omega⟩ lo (by change q % 2=1; omega) comp

theorem frozen_of_bands
    (b9 : SmallBand 9)
    (b15 : SmallBand 15)
    (b21 : SmallBand 21)
    (b25 : SmallBand 25)
    (b27 : SmallBand 27)
    (b33 : SmallBand 33)
    (b35 : SmallBand 35)
    (b39 : SmallBand 39)
    (b45 : SmallBand 45)
    (b49 : SmallBand 49)
    (b51 : SmallBand 51)
    : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → (10 : ℕ) ^ (11 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) := by
  intro q a n qlo qhi odd comp ha hc _ hl hu
  change |FiniteBand.psi q a n-(n:ℝ)/q.totient| ≤ 4*Real.sqrt n
  rcases moduli qlo qhi odd comp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b9 ha hc hl.le hu
  · exact b15 ha hc hl.le hu
  · exact b21 ha hc hl.le hu
  · exact b25 ha hc hl.le hu
  · exact b27 ha hc hl.le hu
  · exact b33 ha hc hl.le hu
  · exact b35 ha hc hl.le hu
  · exact b39 ha hc hl.le hu
  · exact b45 ha hc hl.le hu
  · exact b49 ha hc hl.le hu
  · exact b51 ha hc hl.le hu

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceGeometryTable262144P2S1Details
end SourceGeometryTable262144P2S1Details
open SourceGeometryTable262144P2S1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable262144P2S1Details.original : GeometryColumns 12 (fun i => phaseLower bandLayout262144 2 1 (0+i)) (fun i => phaseStop bandLayout262144 2 1 (0+i)) :=
  phaseGeometry _ phaseRoom262144 2 1 0 12 (by decide) fastEdges262144_2_1.property (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable262144P2S1Details.numlower : {v : ℕ // v=original.lower} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable262144P2S1Details.numstop : {v : ℕ // v=original.stop} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable262144P2S1Details.numroot : {v : ℕ // v=original.root} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

noncomputable def geo262144_2_1 : GeometryColumns 12 (phaseLower bandLayout262144 2 1) (phaseStop bandLayout262144 2 1) := RegionSpec.atZero (original.memo numlower numstop numroot)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow27D3 : GridRow grid27 3 :=
  memoGridRow cyclotomicProduct27D3 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn27D3C0
    | ⟨1, _⟩ => cyclotomicColumn27D3C1
    | ⟨2, _⟩ => cyclotomicColumn27D3C2
    | ⟨3, _⟩ => cyclotomicColumn27D3C3
    | ⟨4, _⟩ => cyclotomicColumn27D3C4
    | ⟨5, _⟩ => cyclotomicColumn27D3C5
    | ⟨6, _⟩ => cyclotomicColumn27D3C6
    | ⟨7, _⟩ => cyclotomicColumn27D3C7
    | ⟨8, _⟩ => cyclotomicColumn27D3C8
    | ⟨9, _⟩ => cyclotomicColumn27D3C9
    | ⟨10, _⟩ => cyclotomicColumn27D3C10
    | ⟨11, _⟩ => cyclotomicColumn27D3C11
    | ⟨12, _⟩ => cyclotomicColumn27D3C12
    | ⟨13, _⟩ => cyclotomicColumn27D3C13
    | ⟨14, _⟩ => cyclotomicColumn27D3C14
    | ⟨15, _⟩ => cyclotomicColumn27D3C15
    | ⟨16, _⟩ => cyclotomicColumn27D3C16
    | ⟨17, _⟩ => cyclotomicColumn27D3C17
    | ⟨k+18, hk⟩ => False.elim (by change k+18 < 18 at hk; omega))

noncomputable def row27_3 : GridRow grid27 3 := cyclotomicRow27D3

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples27D4 : ℕ → ℕ
  | 0 => cyclotomicValue27D4T0.val
  | 1 => cyclotomicValue27D4T1.val
  | 2 => cyclotomicValue27D4T2.val
  | 3 => cyclotomicValue27D4T3.val
  | 4 => cyclotomicValue27D4T4.val
  | 5 => cyclotomicValue27D4T5.val
  | 6 => cyclotomicValue27D4T6.val
  | 7 => cyclotomicValue27D4T7.val
  | 8 => cyclotomicValue27D4T8.val
  | 9 => cyclotomicValue27D4T9.val
  | 10 => cyclotomicValue27D4T10.val
  | 11 => cyclotomicValue27D4T11.val
  | 12 => cyclotomicValue27D4T12.val
  | 13 => cyclotomicValue27D4T13.val
  | 14 => cyclotomicValue27D4T14.val
  | 15 => cyclotomicValue27D4T15.val
  | 16 => cyclotomicValue27D4T16.val
  | 17 => cyclotomicValue27D4T17.val
  | 18 => cyclotomicValue27D4T18.val
  | 19 => cyclotomicValue27D4T19.val
  | 20 => cyclotomicValue27D4T20.val
  | 21 => cyclotomicValue27D4T21.val
  | 22 => cyclotomicValue27D4T22.val
  | 23 => cyclotomicValue27D4T23.val
  | 24 => cyclotomicValue27D4T24.val
  | 25 => cyclotomicValue27D4T25.val
  | 26 => cyclotomicValue27D4T26.val
  | 27 => cyclotomicValue27D4T27.val
  | 28 => cyclotomicValue27D4T28.val
  | 29 => cyclotomicValue27D4T29.val
  | _ => 0

private theorem storedPoints27D4 : ∀ t : Fin 30, cyclotomicSamples27D4 t.val = cyclotomicPoint27D4 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue27D4T0.property
    | ⟨1, _⟩ => cyclotomicValue27D4T1.property
    | ⟨2, _⟩ => cyclotomicValue27D4T2.property
    | ⟨3, _⟩ => cyclotomicValue27D4T3.property
    | ⟨4, _⟩ => cyclotomicValue27D4T4.property
    | ⟨5, _⟩ => cyclotomicValue27D4T5.property
    | ⟨6, _⟩ => cyclotomicValue27D4T6.property
    | ⟨7, _⟩ => cyclotomicValue27D4T7.property
    | ⟨8, _⟩ => cyclotomicValue27D4T8.property
    | ⟨9, _⟩ => cyclotomicValue27D4T9.property
    | ⟨10, _⟩ => cyclotomicValue27D4T10.property
    | ⟨11, _⟩ => cyclotomicValue27D4T11.property
    | ⟨12, _⟩ => cyclotomicValue27D4T12.property
    | ⟨13, _⟩ => cyclotomicValue27D4T13.property
    | ⟨14, _⟩ => cyclotomicValue27D4T14.property
    | ⟨15, _⟩ => cyclotomicValue27D4T15.property
    | ⟨16, _⟩ => cyclotomicValue27D4T16.property
    | ⟨17, _⟩ => cyclotomicValue27D4T17.property
    | ⟨18, _⟩ => cyclotomicValue27D4T18.property
    | ⟨19, _⟩ => cyclotomicValue27D4T19.property
    | ⟨20, _⟩ => cyclotomicValue27D4T20.property
    | ⟨21, _⟩ => cyclotomicValue27D4T21.property
    | ⟨22, _⟩ => cyclotomicValue27D4T22.property
    | ⟨23, _⟩ => cyclotomicValue27D4T23.property
    | ⟨24, _⟩ => cyclotomicValue27D4T24.property
    | ⟨25, _⟩ => cyclotomicValue27D4T25.property
    | ⟨26, _⟩ => cyclotomicValue27D4T26.property
    | ⟨27, _⟩ => cyclotomicValue27D4T27.property
    | ⟨28, _⟩ => cyclotomicValue27D4T28.property
    | ⟨29, _⟩ => cyclotomicValue27D4T29.property
    | ⟨k+30, hk⟩ => False.elim (by change k+30 < 30 at hk; omega)

noncomputable def cyclotomicProduct27D4 : GridRow grid27 4 :=
  GroupProduct.signedRow (grid:=grid27) (a:=2) (b:=2) Cyclotomic27.plan row27_2 row27_2 true (fun _ => rfl) cyclotomicSamples27D4 (fun t ht => storedPoints27D4 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint27D5 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic27.plan (26*gridSpan grid27 5) t row27_2.data row27_3.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint27D6 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic27.plan (26*gridSpan grid27 6) t row27_3.data row27_3.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C0 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 0 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C1 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 1 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C2 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 2 cyclotomicSamples27D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C12 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 12 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C13 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 13 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C14 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 14 cyclotomicSamples27D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C15 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 15 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C16 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 16 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C17 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 17 cyclotomicSamples27D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C3 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 3 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C4 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 4 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C5 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 5 cyclotomicSamples27D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C6 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 6 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C7 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 7 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C8 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 8 cyclotomicSamples27D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C9 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 9 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C10 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 10 cyclotomicSamples27D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D4C11 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 4) 11 cyclotomicSamples27D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D5T21 := savedNatural (cyclotomicPoint27D5 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D5T22 := savedNatural (cyclotomicPoint27D5 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D5T23 := savedNatural (cyclotomicPoint27D5 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D6T0 := savedNatural (cyclotomicPoint27D6 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D6T1 := savedNatural (cyclotomicPoint27D6 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D6T2 := savedNatural (cyclotomicPoint27D6 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D6T21 := savedNatural (cyclotomicPoint27D6 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D6T22 := savedNatural (cyclotomicPoint27D6 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D6T23 := savedNatural (cyclotomicPoint27D6 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow27D4 : GridRow grid27 4 :=
  memoGridRow cyclotomicProduct27D4 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn27D4C0
    | ⟨1, _⟩ => cyclotomicColumn27D4C1
    | ⟨2, _⟩ => cyclotomicColumn27D4C2
    | ⟨3, _⟩ => cyclotomicColumn27D4C3
    | ⟨4, _⟩ => cyclotomicColumn27D4C4
    | ⟨5, _⟩ => cyclotomicColumn27D4C5
    | ⟨6, _⟩ => cyclotomicColumn27D4C6
    | ⟨7, _⟩ => cyclotomicColumn27D4C7
    | ⟨8, _⟩ => cyclotomicColumn27D4C8
    | ⟨9, _⟩ => cyclotomicColumn27D4C9
    | ⟨10, _⟩ => cyclotomicColumn27D4C10
    | ⟨11, _⟩ => cyclotomicColumn27D4C11
    | ⟨12, _⟩ => cyclotomicColumn27D4C12
    | ⟨13, _⟩ => cyclotomicColumn27D4C13
    | ⟨14, _⟩ => cyclotomicColumn27D4C14
    | ⟨15, _⟩ => cyclotomicColumn27D4C15
    | ⟨16, _⟩ => cyclotomicColumn27D4C16
    | ⟨17, _⟩ => cyclotomicColumn27D4C17
    | ⟨k+18, hk⟩ => False.elim (by change k+18 < 18 at hk; omega))

noncomputable def row27_4 : GridRow grid27 4 := cyclotomicRow27D4

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint27D7 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic27.plan (26*gridSpan grid27 7) t row27_3.data row27_4.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D7T3 := savedNatural (cyclotomicPoint27D7 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D7T4 := savedNatural (cyclotomicPoint27D7 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D7T5 := savedNatural (cyclotomicPoint27D7 5)

end Goldbach.SmallCompositeAP.SortedRows
end

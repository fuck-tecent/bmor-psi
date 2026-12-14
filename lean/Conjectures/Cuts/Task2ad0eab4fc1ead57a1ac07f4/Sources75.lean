import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources60
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources7

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C0 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 0 cyclotomicSamples27D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C1 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 1 cyclotomicSamples27D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C2 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 2 cyclotomicSamples27D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C12 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 12 cyclotomicSamples27D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C13 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 13 cyclotomicSamples27D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C14 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 14 cyclotomicSamples27D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C3 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 3 cyclotomicSamples27D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C4 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 4 cyclotomicSamples27D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C5 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 5 cyclotomicSamples27D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C9 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 9 cyclotomicSamples27D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C10 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 10 cyclotomicSamples27D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn27D2C11 := savedNatural (GroupProduct.signedResult Cyclotomic27.plan (26*gridSpan grid27 2) 11 cyclotomicSamples27D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At992Certificate : PLift (DiscrepancyRange33 992 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At992 : DiscrepancyRange33 992 32 := rankRun33At992Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers

theorem fits_grid15 {k c : ℕ} (hk : k ≤ 7) (hc : c < residueMap15.count) (sc : Scalar 9 k) : GridFits grid15 k c := by
  intro i hi
  rw [grid_coeff grid15 hc]
  have j : k*grid15.base+i ≤ 28973225 := by
    change i < 28973225+1-k*grid15.base at hi
    omega
  have last : 28973225/2 ≤ nodeBin 9 (cellCount 9) := by decide +kernel
  exact residue_count_fits_double (ref:=9) (by decide) (by decide) hk sc ((Nat.div_le_div_right j).trans last)

theorem fits_coordinates {q r k c : ℕ} (coords : ResidueTable q) (valid : coords.Valid) (positive : 0 < q) (hr : HistBank.Good r)
    (space : ((seed r+1:ℕ):ℝ) ≤ Edges.scale*(1+250*(q:ℝ)/10^9)) (hc : c < coords.count) (sc : Scalar r k) :
    GridFits (referenceWith coords valid positive hr space) k c := by
  let g := referenceWith coords valid positive hr space
  intro i hi
  rw [grid_coeff g hc]
  have j : k*g.base+i ≤ startBin r := by change i < startBin r+1-k*g.base at hi; omega
  have endBin : startBin r ≤ nodeBin r (cellCount r) := by rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel
  have w : width r ≤ 26 := by rcases hr with rfl | rfl | rfl | rfl <;> decide
  exact (residue_count_fits (q:=q) (a:=coords.residue c) hr sc (j.trans endBin)).trans_le
    (Nat.pow_le_pow_right (by decide) w)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow27D2 : GridRow grid27 2 :=
  memoGridRow cyclotomicProduct27D2 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn27D2C0
    | ⟨1, _⟩ => cyclotomicColumn27D2C1
    | ⟨2, _⟩ => cyclotomicColumn27D2C2
    | ⟨3, _⟩ => cyclotomicColumn27D2C3
    | ⟨4, _⟩ => cyclotomicColumn27D2C4
    | ⟨5, _⟩ => cyclotomicColumn27D2C5
    | ⟨6, _⟩ => cyclotomicColumn27D2C6
    | ⟨7, _⟩ => cyclotomicColumn27D2C7
    | ⟨8, _⟩ => cyclotomicColumn27D2C8
    | ⟨9, _⟩ => cyclotomicColumn27D2C9
    | ⟨10, _⟩ => cyclotomicColumn27D2C10
    | ⟨11, _⟩ => cyclotomicColumn27D2C11
    | ⟨12, _⟩ => cyclotomicColumn27D2C12
    | ⟨13, _⟩ => cyclotomicColumn27D2C13
    | ⟨14, _⟩ => cyclotomicColumn27D2C14
    | ⟨15, _⟩ => cyclotomicColumn27D2C15
    | ⟨16, _⟩ => cyclotomicColumn27D2C16
    | ⟨17, _⟩ => cyclotomicColumn27D2C17
    | ⟨k+18, hk⟩ => False.elim (by change k+18 < 18 at hk; omega))

noncomputable def row27_2 : GridRow grid27 2 := cyclotomicRow27D2

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint27D3 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic27.plan (26*gridSpan grid27 3) t row27_1.data row27_2.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint27D4 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic27.plan (26*gridSpan grid27 4) t row27_2.data row27_2.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T0 := savedNatural (cyclotomicPoint27D3 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T1 := savedNatural (cyclotomicPoint27D3 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T2 := savedNatural (cyclotomicPoint27D3 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T18 := savedNatural (cyclotomicPoint27D3 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T19 := savedNatural (cyclotomicPoint27D3 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T20 := savedNatural (cyclotomicPoint27D3 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T21 := savedNatural (cyclotomicPoint27D3 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T22 := savedNatural (cyclotomicPoint27D3 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T23 := savedNatural (cyclotomicPoint27D3 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T27 := savedNatural (cyclotomicPoint27D3 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T28 := savedNatural (cyclotomicPoint27D3 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T29 := savedNatural (cyclotomicPoint27D3 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T3 := savedNatural (cyclotomicPoint27D3 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T4 := savedNatural (cyclotomicPoint27D3 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T5 := savedNatural (cyclotomicPoint27D3 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T9 := savedNatural (cyclotomicPoint27D3 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T10 := savedNatural (cyclotomicPoint27D3 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue27D3T11 := savedNatural (cyclotomicPoint27D3 11)

end Goldbach.SmallCompositeAP.SortedRows
end

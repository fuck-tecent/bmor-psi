import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources14
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources33
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources57
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources71
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources83

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C3P3S2K7False :=
  binFromAdjacent9 savedRow9_7 (referenceScalar9 ⟨6,by decide⟩) (by decide) 3 0 3 0 2 262131 false (by decide) (by decide) (by decide) binMoment9C3P0S0K7False (savedNatural (adjacentSample9 savedRow9_7 3 3 2 (refinedLayout9.firstBin 0 0+4*262131) 262131 false binMoment9C3P0S0K7False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C3P3S2K7True :=
  binFromAdjacent9 savedRow9_7 (referenceScalar9 ⟨6,by decide⟩) (by decide) 3 0 3 0 2 262131 true (by decide) (by decide) (by decide) binMoment9C3P0S0K7True (savedNatural (adjacentSample9 savedRow9_7 3 3 2 (refinedLayout9.firstBin 0 0+4*262131) 262131 true binMoment9C3P0S0K7True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D3C6 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 3) 6 cyclotomicSamples15D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D3C7 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 3) 7 cyclotomicSamples15D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D4C0 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 4) 0 cyclotomicSamples15D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D4C1 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 4) 1 cyclotomicSamples15D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D4C2 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 4) 2 cyclotomicSamples15D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D4C3 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 4) 3 cyclotomicSamples15D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D4C4 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 4) 4 cyclotomicSamples15D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D4C5 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 4) 5 cyclotomicSamples15D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D4C6 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 4) 6 cyclotomicSamples15D4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D4C7 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 4) 7 cyclotomicSamples15D4)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

private noncomputable def shape27Certificate : PLift (LayoutRoom grid27 bandLayout524288) :=
  ⟨by
  constructor <;> decide +kernel⟩

theorem shape27 : LayoutRoom grid27 bandLayout524288 := shape27Certificate.down

private noncomputable def scanRoom27Certificate : PLift (ScanRoom bandLayout524288) :=
  ⟨by
  unfold ScanRoom
  decide +kernel⟩

theorem scanRoom27 : ScanRoom bandLayout524288 := scanRoom27Certificate.down

noncomputable def sortedTarget27 (u : Bool) (j : ℕ) :=
  coverTarget u 524288 j (enclosedLow seed524288 j) (enclosedEnd seed524288 j) 18 341 uniformTable27.slope uniformTable27.budget uniformTable27.offset

theorem sorted_band_from_checks27 {a n : ℕ} (ha : a < 27) (hc : a.Coprime 27)
    (checks : LayoutChecks bandLayout524288 27 a sortedTarget27) (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 27 a n-(n:ℝ)/(27:ℕ).totient|≤4*Real.sqrt n := by
  apply bandLayout524288.band_of_checks sortedTarget27 _ checks hl hu
  intro n j low high bin
  dsimp only
  intro lb ub
  exact uniformTable27.cell unit524288 (by decide : 0 < 18) (by decide) wheelStage27.correct
    (by decide) (by decide) (by decide) ha hc (by decide +kernel) (by decide +kernel) (by decide +kernel)
    uniform_density27 low high bin rfl lb ub

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow15D3 : GridRow grid15 3 :=
  memoGridRow cyclotomicProduct15D3 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn15D3C0
    | ⟨1, _⟩ => cyclotomicColumn15D3C1
    | ⟨2, _⟩ => cyclotomicColumn15D3C2
    | ⟨3, _⟩ => cyclotomicColumn15D3C3
    | ⟨4, _⟩ => cyclotomicColumn15D3C4
    | ⟨5, _⟩ => cyclotomicColumn15D3C5
    | ⟨6, _⟩ => cyclotomicColumn15D3C6
    | ⟨7, _⟩ => cyclotomicColumn15D3C7
    | ⟨k+8, hk⟩ => False.elim (by change k+8 < 8 at hk; omega))

noncomputable def row15_3 : GridRow grid15 3 := cyclotomicRow15D3

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow15D4 : GridRow grid15 4 :=
  memoGridRow cyclotomicProduct15D4 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn15D4C0
    | ⟨1, _⟩ => cyclotomicColumn15D4C1
    | ⟨2, _⟩ => cyclotomicColumn15D4C2
    | ⟨3, _⟩ => cyclotomicColumn15D4C3
    | ⟨4, _⟩ => cyclotomicColumn15D4C4
    | ⟨5, _⟩ => cyclotomicColumn15D4C5
    | ⟨6, _⟩ => cyclotomicColumn15D4C6
    | ⟨7, _⟩ => cyclotomicColumn15D4C7
    | ⟨k+8, hk⟩ => False.elim (by change k+8 < 8 at hk; omega))

noncomputable def row15_4 : GridRow grid15 4 := cyclotomicRow15D4

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint15D5 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic15.plan (26*gridSpan grid15 5) t row15_2.data row15_3.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint15D6 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic15.plan (26*gridSpan grid15 6) t row15_3.data row15_3.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint15D7 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic15.plan (26*gridSpan grid15 7) t row15_3.data row15_4.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D5T0 := savedNatural (cyclotomicPoint15D5 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D5T1 := savedNatural (cyclotomicPoint15D5 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D5T2 := savedNatural (cyclotomicPoint15D5 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D5T3 := savedNatural (cyclotomicPoint15D5 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D5T4 := savedNatural (cyclotomicPoint15D5 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D5T5 := savedNatural (cyclotomicPoint15D5 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D5T6 := savedNatural (cyclotomicPoint15D5 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D5T7 := savedNatural (cyclotomicPoint15D5 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D5T8 := savedNatural (cyclotomicPoint15D5 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T0 := savedNatural (cyclotomicPoint15D6 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T1 := savedNatural (cyclotomicPoint15D6 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T2 := savedNatural (cyclotomicPoint15D6 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T3 := savedNatural (cyclotomicPoint15D6 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T4 := savedNatural (cyclotomicPoint15D6 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T5 := savedNatural (cyclotomicPoint15D6 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T6 := savedNatural (cyclotomicPoint15D6 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T7 := savedNatural (cyclotomicPoint15D6 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T8 := savedNatural (cyclotomicPoint15D6 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D6T9 := savedNatural (cyclotomicPoint15D6 9)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T0 := savedNatural (cyclotomicPoint15D7 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T1 := savedNatural (cyclotomicPoint15D7 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T2 := savedNatural (cyclotomicPoint15D7 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T3 := savedNatural (cyclotomicPoint15D7 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T4 := savedNatural (cyclotomicPoint15D7 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T5 := savedNatural (cyclotomicPoint15D7 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T6 := savedNatural (cyclotomicPoint15D7 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T7 := savedNatural (cyclotomicPoint15D7 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T8 := savedNatural (cyclotomicPoint15D7 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue15D7T9 := savedNatural (cyclotomicPoint15D7 9)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples15D6 : ℕ → ℕ
  | 0 => cyclotomicValue15D6T0.val
  | 1 => cyclotomicValue15D6T1.val
  | 2 => cyclotomicValue15D6T2.val
  | 3 => cyclotomicValue15D6T3.val
  | 4 => cyclotomicValue15D6T4.val
  | 5 => cyclotomicValue15D6T5.val
  | 6 => cyclotomicValue15D6T6.val
  | 7 => cyclotomicValue15D6T7.val
  | 8 => cyclotomicValue15D6T8.val
  | 9 => cyclotomicValue15D6T9.val
  | _ => 0

private theorem storedPoints15D6 : ∀ t : Fin 10, cyclotomicSamples15D6 t.val = cyclotomicPoint15D6 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue15D6T0.property
    | ⟨1, _⟩ => cyclotomicValue15D6T1.property
    | ⟨2, _⟩ => cyclotomicValue15D6T2.property
    | ⟨3, _⟩ => cyclotomicValue15D6T3.property
    | ⟨4, _⟩ => cyclotomicValue15D6T4.property
    | ⟨5, _⟩ => cyclotomicValue15D6T5.property
    | ⟨6, _⟩ => cyclotomicValue15D6T6.property
    | ⟨7, _⟩ => cyclotomicValue15D6T7.property
    | ⟨8, _⟩ => cyclotomicValue15D6T8.property
    | ⟨9, _⟩ => cyclotomicValue15D6T9.property
    | ⟨k+10, hk⟩ => False.elim (by change k+10 < 10 at hk; omega)

noncomputable def cyclotomicProduct15D6 : GridRow grid15 6 :=
  GroupProduct.signedRow (grid:=grid15) (a:=3) (b:=3) Cyclotomic15.plan row15_3 row15_3 true (fun _ => rfl) cyclotomicSamples15D6 (fun t ht => storedPoints15D6 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples15D7 : ℕ → ℕ
  | 0 => cyclotomicValue15D7T0.val
  | 1 => cyclotomicValue15D7T1.val
  | 2 => cyclotomicValue15D7T2.val
  | 3 => cyclotomicValue15D7T3.val
  | 4 => cyclotomicValue15D7T4.val
  | 5 => cyclotomicValue15D7T5.val
  | 6 => cyclotomicValue15D7T6.val
  | 7 => cyclotomicValue15D7T7.val
  | 8 => cyclotomicValue15D7T8.val
  | 9 => cyclotomicValue15D7T9.val
  | _ => 0

private theorem storedPoints15D7 : ∀ t : Fin 10, cyclotomicSamples15D7 t.val = cyclotomicPoint15D7 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue15D7T0.property
    | ⟨1, _⟩ => cyclotomicValue15D7T1.property
    | ⟨2, _⟩ => cyclotomicValue15D7T2.property
    | ⟨3, _⟩ => cyclotomicValue15D7T3.property
    | ⟨4, _⟩ => cyclotomicValue15D7T4.property
    | ⟨5, _⟩ => cyclotomicValue15D7T5.property
    | ⟨6, _⟩ => cyclotomicValue15D7T6.property
    | ⟨7, _⟩ => cyclotomicValue15D7T7.property
    | ⟨8, _⟩ => cyclotomicValue15D7T8.property
    | ⟨9, _⟩ => cyclotomicValue15D7T9.property
    | ⟨k+10, hk⟩ => False.elim (by change k+10 < 10 at hk; omega)

noncomputable def cyclotomicProduct15D7 : GridRow grid15 7 :=
  GroupProduct.signedRow (grid:=grid15) (a:=3) (b:=4) Cyclotomic15.plan row15_3 row15_4 false (by intro h; cases h) cyclotomicSamples15D7 (fun t ht => storedPoints15D7 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D7C3 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 7) 3 cyclotomicSamples15D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D7C4 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 7) 4 cyclotomicSamples15D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn15D7C5 := savedNatural (GroupProduct.signedResult Cyclotomic15.plan (26*gridSpan grid15 7) 5 cyclotomicSamples15D7)

end Goldbach.SmallCompositeAP.SortedRows
end

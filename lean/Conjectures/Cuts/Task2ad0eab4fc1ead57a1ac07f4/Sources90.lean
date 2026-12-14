import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources30
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources61
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources67
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources75
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources77

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D3C0 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 3) 0 cyclotomicSamples21D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D3C1 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 3) 1 cyclotomicSamples21D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D3C2 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 3) 2 cyclotomicSamples21D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D3C3 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 3) 3 cyclotomicSamples21D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D3C4 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 3) 4 cyclotomicSamples21D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D3C5 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 3) 5 cyclotomicSamples21D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D3C6 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 3) 6 cyclotomicSamples21D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D3C7 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 3) 7 cyclotomicSamples21D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D3C8 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 3) 8 cyclotomicSamples21D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow21D3 : GridRow grid21 3 :=
  memoGridRow cyclotomicProduct21D3 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn21D3C0
    | ⟨1, _⟩ => cyclotomicColumn21D3C1
    | ⟨2, _⟩ => cyclotomicColumn21D3C2
    | ⟨3, _⟩ => cyclotomicColumn21D3C3
    | ⟨4, _⟩ => cyclotomicColumn21D3C4
    | ⟨5, _⟩ => cyclotomicColumn21D3C5
    | ⟨6, _⟩ => cyclotomicColumn21D3C6
    | ⟨7, _⟩ => cyclotomicColumn21D3C7
    | ⟨8, _⟩ => cyclotomicColumn21D3C8
    | ⟨9, _⟩ => cyclotomicColumn21D3C9
    | ⟨10, _⟩ => cyclotomicColumn21D3C10
    | ⟨11, _⟩ => cyclotomicColumn21D3C11
    | ⟨k+12, hk⟩ => False.elim (by change k+12 < 12 at hk; omega))

noncomputable def row21_3 : GridRow grid21 3 := cyclotomicRow21D3

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint21D5 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic21.plan (26*gridSpan grid21 5) t row21_2.data row21_3.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint21D6 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic21.plan (26*gridSpan grid21 6) t row21_3.data row21_3.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint21D7 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic21.plan (26*gridSpan grid21 7) t row21_3.data row21_4.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T0 := savedNatural (cyclotomicPoint21D5 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T1 := savedNatural (cyclotomicPoint21D5 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T2 := savedNatural (cyclotomicPoint21D5 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T12 := savedNatural (cyclotomicPoint21D5 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T13 := savedNatural (cyclotomicPoint21D5 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T14 := savedNatural (cyclotomicPoint21D5 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T15 := savedNatural (cyclotomicPoint21D5 15)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T3 := savedNatural (cyclotomicPoint21D5 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T4 := savedNatural (cyclotomicPoint21D5 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T5 := savedNatural (cyclotomicPoint21D5 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T6 := savedNatural (cyclotomicPoint21D5 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T7 := savedNatural (cyclotomicPoint21D5 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T8 := savedNatural (cyclotomicPoint21D5 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T9 := savedNatural (cyclotomicPoint21D5 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T10 := savedNatural (cyclotomicPoint21D5 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D5T11 := savedNatural (cyclotomicPoint21D5 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T0 := savedNatural (cyclotomicPoint21D6 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T1 := savedNatural (cyclotomicPoint21D6 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T2 := savedNatural (cyclotomicPoint21D6 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T12 := savedNatural (cyclotomicPoint21D6 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T13 := savedNatural (cyclotomicPoint21D6 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T14 := savedNatural (cyclotomicPoint21D6 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T15 := savedNatural (cyclotomicPoint21D6 15)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T3 := savedNatural (cyclotomicPoint21D6 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T4 := savedNatural (cyclotomicPoint21D6 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T5 := savedNatural (cyclotomicPoint21D6 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T6 := savedNatural (cyclotomicPoint21D6 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T7 := savedNatural (cyclotomicPoint21D6 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T8 := savedNatural (cyclotomicPoint21D6 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T9 := savedNatural (cyclotomicPoint21D6 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T10 := savedNatural (cyclotomicPoint21D6 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D6T11 := savedNatural (cyclotomicPoint21D6 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T0 := savedNatural (cyclotomicPoint21D7 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T1 := savedNatural (cyclotomicPoint21D7 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T2 := savedNatural (cyclotomicPoint21D7 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T12 := savedNatural (cyclotomicPoint21D7 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T13 := savedNatural (cyclotomicPoint21D7 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T14 := savedNatural (cyclotomicPoint21D7 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T15 := savedNatural (cyclotomicPoint21D7 15)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T3 := savedNatural (cyclotomicPoint21D7 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T4 := savedNatural (cyclotomicPoint21D7 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T5 := savedNatural (cyclotomicPoint21D7 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T6 := savedNatural (cyclotomicPoint21D7 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T7 := savedNatural (cyclotomicPoint21D7 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T8 := savedNatural (cyclotomicPoint21D7 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T9 := savedNatural (cyclotomicPoint21D7 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T10 := savedNatural (cyclotomicPoint21D7 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D7T11 := savedNatural (cyclotomicPoint21D7 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples21D5 : ℕ → ℕ
  | 0 => cyclotomicValue21D5T0.val
  | 1 => cyclotomicValue21D5T1.val
  | 2 => cyclotomicValue21D5T2.val
  | 3 => cyclotomicValue21D5T3.val
  | 4 => cyclotomicValue21D5T4.val
  | 5 => cyclotomicValue21D5T5.val
  | 6 => cyclotomicValue21D5T6.val
  | 7 => cyclotomicValue21D5T7.val
  | 8 => cyclotomicValue21D5T8.val
  | 9 => cyclotomicValue21D5T9.val
  | 10 => cyclotomicValue21D5T10.val
  | 11 => cyclotomicValue21D5T11.val
  | 12 => cyclotomicValue21D5T12.val
  | 13 => cyclotomicValue21D5T13.val
  | 14 => cyclotomicValue21D5T14.val
  | 15 => cyclotomicValue21D5T15.val
  | _ => 0

private theorem storedPoints21D5 : ∀ t : Fin 16, cyclotomicSamples21D5 t.val = cyclotomicPoint21D5 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue21D5T0.property
    | ⟨1, _⟩ => cyclotomicValue21D5T1.property
    | ⟨2, _⟩ => cyclotomicValue21D5T2.property
    | ⟨3, _⟩ => cyclotomicValue21D5T3.property
    | ⟨4, _⟩ => cyclotomicValue21D5T4.property
    | ⟨5, _⟩ => cyclotomicValue21D5T5.property
    | ⟨6, _⟩ => cyclotomicValue21D5T6.property
    | ⟨7, _⟩ => cyclotomicValue21D5T7.property
    | ⟨8, _⟩ => cyclotomicValue21D5T8.property
    | ⟨9, _⟩ => cyclotomicValue21D5T9.property
    | ⟨10, _⟩ => cyclotomicValue21D5T10.property
    | ⟨11, _⟩ => cyclotomicValue21D5T11.property
    | ⟨12, _⟩ => cyclotomicValue21D5T12.property
    | ⟨13, _⟩ => cyclotomicValue21D5T13.property
    | ⟨14, _⟩ => cyclotomicValue21D5T14.property
    | ⟨15, _⟩ => cyclotomicValue21D5T15.property
    | ⟨k+16, hk⟩ => False.elim (by change k+16 < 16 at hk; omega)

noncomputable def cyclotomicProduct21D5 : GridRow grid21 5 :=
  GroupProduct.signedRow (grid:=grid21) (a:=2) (b:=3) Cyclotomic21.plan row21_2 row21_3 false (by intro h; cases h) cyclotomicSamples21D5 (fun t ht => storedPoints21D5 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples21D6 : ℕ → ℕ
  | 0 => cyclotomicValue21D6T0.val
  | 1 => cyclotomicValue21D6T1.val
  | 2 => cyclotomicValue21D6T2.val
  | 3 => cyclotomicValue21D6T3.val
  | 4 => cyclotomicValue21D6T4.val
  | 5 => cyclotomicValue21D6T5.val
  | 6 => cyclotomicValue21D6T6.val
  | 7 => cyclotomicValue21D6T7.val
  | 8 => cyclotomicValue21D6T8.val
  | 9 => cyclotomicValue21D6T9.val
  | 10 => cyclotomicValue21D6T10.val
  | 11 => cyclotomicValue21D6T11.val
  | 12 => cyclotomicValue21D6T12.val
  | 13 => cyclotomicValue21D6T13.val
  | 14 => cyclotomicValue21D6T14.val
  | 15 => cyclotomicValue21D6T15.val
  | _ => 0

private theorem storedPoints21D6 : ∀ t : Fin 16, cyclotomicSamples21D6 t.val = cyclotomicPoint21D6 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue21D6T0.property
    | ⟨1, _⟩ => cyclotomicValue21D6T1.property
    | ⟨2, _⟩ => cyclotomicValue21D6T2.property
    | ⟨3, _⟩ => cyclotomicValue21D6T3.property
    | ⟨4, _⟩ => cyclotomicValue21D6T4.property
    | ⟨5, _⟩ => cyclotomicValue21D6T5.property
    | ⟨6, _⟩ => cyclotomicValue21D6T6.property
    | ⟨7, _⟩ => cyclotomicValue21D6T7.property
    | ⟨8, _⟩ => cyclotomicValue21D6T8.property
    | ⟨9, _⟩ => cyclotomicValue21D6T9.property
    | ⟨10, _⟩ => cyclotomicValue21D6T10.property
    | ⟨11, _⟩ => cyclotomicValue21D6T11.property
    | ⟨12, _⟩ => cyclotomicValue21D6T12.property
    | ⟨13, _⟩ => cyclotomicValue21D6T13.property
    | ⟨14, _⟩ => cyclotomicValue21D6T14.property
    | ⟨15, _⟩ => cyclotomicValue21D6T15.property
    | ⟨k+16, hk⟩ => False.elim (by change k+16 < 16 at hk; omega)

noncomputable def cyclotomicProduct21D6 : GridRow grid21 6 :=
  GroupProduct.signedRow (grid:=grid21) (a:=3) (b:=3) Cyclotomic21.plan row21_3 row21_3 true (fun _ => rfl) cyclotomicSamples21D6 (fun t ht => storedPoints21D6 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples21D7 : ℕ → ℕ
  | 0 => cyclotomicValue21D7T0.val
  | 1 => cyclotomicValue21D7T1.val
  | 2 => cyclotomicValue21D7T2.val
  | 3 => cyclotomicValue21D7T3.val
  | 4 => cyclotomicValue21D7T4.val
  | 5 => cyclotomicValue21D7T5.val
  | 6 => cyclotomicValue21D7T6.val
  | 7 => cyclotomicValue21D7T7.val
  | 8 => cyclotomicValue21D7T8.val
  | 9 => cyclotomicValue21D7T9.val
  | 10 => cyclotomicValue21D7T10.val
  | 11 => cyclotomicValue21D7T11.val
  | 12 => cyclotomicValue21D7T12.val
  | 13 => cyclotomicValue21D7T13.val
  | 14 => cyclotomicValue21D7T14.val
  | 15 => cyclotomicValue21D7T15.val
  | _ => 0

private theorem storedPoints21D7 : ∀ t : Fin 16, cyclotomicSamples21D7 t.val = cyclotomicPoint21D7 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue21D7T0.property
    | ⟨1, _⟩ => cyclotomicValue21D7T1.property
    | ⟨2, _⟩ => cyclotomicValue21D7T2.property
    | ⟨3, _⟩ => cyclotomicValue21D7T3.property
    | ⟨4, _⟩ => cyclotomicValue21D7T4.property
    | ⟨5, _⟩ => cyclotomicValue21D7T5.property
    | ⟨6, _⟩ => cyclotomicValue21D7T6.property
    | ⟨7, _⟩ => cyclotomicValue21D7T7.property
    | ⟨8, _⟩ => cyclotomicValue21D7T8.property
    | ⟨9, _⟩ => cyclotomicValue21D7T9.property
    | ⟨10, _⟩ => cyclotomicValue21D7T10.property
    | ⟨11, _⟩ => cyclotomicValue21D7T11.property
    | ⟨12, _⟩ => cyclotomicValue21D7T12.property
    | ⟨13, _⟩ => cyclotomicValue21D7T13.property
    | ⟨14, _⟩ => cyclotomicValue21D7T14.property
    | ⟨15, _⟩ => cyclotomicValue21D7T15.property
    | ⟨k+16, hk⟩ => False.elim (by change k+16 < 16 at hk; omega)

noncomputable def cyclotomicProduct21D7 : GridRow grid21 7 :=
  GroupProduct.signedRow (grid:=grid21) (a:=3) (b:=4) Cyclotomic21.plan row21_3 row21_4 false (by intro h; cases h) cyclotomicSamples21D7 (fun t ht => storedPoints21D7 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C0 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 0 cyclotomicSamples21D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C1 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 1 cyclotomicSamples21D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C2 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 2 cyclotomicSamples21D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C3 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 3 cyclotomicSamples21D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C4 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 4 cyclotomicSamples21D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C5 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 5 cyclotomicSamples21D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C6 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 6 cyclotomicSamples21D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C7 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 7 cyclotomicSamples21D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C8 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 8 cyclotomicSamples21D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C9 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 9 cyclotomicSamples21D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C10 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 10 cyclotomicSamples21D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D5C11 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 5) 11 cyclotomicSamples21D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C0 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 0 cyclotomicSamples21D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C1 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 1 cyclotomicSamples21D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C2 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 2 cyclotomicSamples21D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C3 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 3 cyclotomicSamples21D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C4 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 4 cyclotomicSamples21D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C5 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 5 cyclotomicSamples21D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C6 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 6 cyclotomicSamples21D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C7 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 7 cyclotomicSamples21D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C8 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 8 cyclotomicSamples21D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C9 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 9 cyclotomicSamples21D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C10 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 10 cyclotomicSamples21D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D6C11 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 6) 11 cyclotomicSamples21D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C0 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 0 cyclotomicSamples21D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C1 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 1 cyclotomicSamples21D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C2 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 2 cyclotomicSamples21D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C3 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 3 cyclotomicSamples21D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C4 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 4 cyclotomicSamples21D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C5 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 5 cyclotomicSamples21D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C6 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 6 cyclotomicSamples21D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C7 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 7 cyclotomicSamples21D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C8 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 8 cyclotomicSamples21D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C9 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 9 cyclotomicSamples21D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C10 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 10 cyclotomicSamples21D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn21D7C11 := savedNatural (GroupProduct.signedResult Cyclotomic21.plan (26*gridSpan grid21 7) 11 cyclotomicSamples21D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow21D5 : GridRow grid21 5 :=
  memoGridRow cyclotomicProduct21D5 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn21D5C0
    | ⟨1, _⟩ => cyclotomicColumn21D5C1
    | ⟨2, _⟩ => cyclotomicColumn21D5C2
    | ⟨3, _⟩ => cyclotomicColumn21D5C3
    | ⟨4, _⟩ => cyclotomicColumn21D5C4
    | ⟨5, _⟩ => cyclotomicColumn21D5C5
    | ⟨6, _⟩ => cyclotomicColumn21D5C6
    | ⟨7, _⟩ => cyclotomicColumn21D5C7
    | ⟨8, _⟩ => cyclotomicColumn21D5C8
    | ⟨9, _⟩ => cyclotomicColumn21D5C9
    | ⟨10, _⟩ => cyclotomicColumn21D5C10
    | ⟨11, _⟩ => cyclotomicColumn21D5C11
    | ⟨k+12, hk⟩ => False.elim (by change k+12 < 12 at hk; omega))

noncomputable def row21_5 : GridRow grid21 5 := cyclotomicRow21D5

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow21D6 : GridRow grid21 6 :=
  memoGridRow cyclotomicProduct21D6 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn21D6C0
    | ⟨1, _⟩ => cyclotomicColumn21D6C1
    | ⟨2, _⟩ => cyclotomicColumn21D6C2
    | ⟨3, _⟩ => cyclotomicColumn21D6C3
    | ⟨4, _⟩ => cyclotomicColumn21D6C4
    | ⟨5, _⟩ => cyclotomicColumn21D6C5
    | ⟨6, _⟩ => cyclotomicColumn21D6C6
    | ⟨7, _⟩ => cyclotomicColumn21D6C7
    | ⟨8, _⟩ => cyclotomicColumn21D6C8
    | ⟨9, _⟩ => cyclotomicColumn21D6C9
    | ⟨10, _⟩ => cyclotomicColumn21D6C10
    | ⟨11, _⟩ => cyclotomicColumn21D6C11
    | ⟨k+12, hk⟩ => False.elim (by change k+12 < 12 at hk; omega))

noncomputable def row21_6 : GridRow grid21 6 := cyclotomicRow21D6

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow21D7 : GridRow grid21 7 :=
  memoGridRow cyclotomicProduct21D7 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn21D7C0
    | ⟨1, _⟩ => cyclotomicColumn21D7C1
    | ⟨2, _⟩ => cyclotomicColumn21D7C2
    | ⟨3, _⟩ => cyclotomicColumn21D7C3
    | ⟨4, _⟩ => cyclotomicColumn21D7C4
    | ⟨5, _⟩ => cyclotomicColumn21D7C5
    | ⟨6, _⟩ => cyclotomicColumn21D7C6
    | ⟨7, _⟩ => cyclotomicColumn21D7C7
    | ⟨8, _⟩ => cyclotomicColumn21D7C8
    | ⟨9, _⟩ => cyclotomicColumn21D7C9
    | ⟨10, _⟩ => cyclotomicColumn21D7C10
    | ⟨11, _⟩ => cyclotomicColumn21D7C11
    | ⟨k+12, hk⟩ => False.elim (by change k+12 < 12 at hk; omega))

noncomputable def row21_7 : GridRow grid21 7 := cyclotomicRow21D7

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

noncomputable def family21 : GridFamily grid21 where
  rows
    | ⟨0,_⟩ => row21_1
    | ⟨1,_⟩ => row21_2
    | ⟨2,_⟩ => row21_3
    | ⟨3,_⟩ => row21_4
    | ⟨4,_⟩ => row21_5
    | ⟨5,_⟩ => row21_6
    | ⟨6,_⟩ => row21_7
    | ⟨k+7,h⟩ => False.elim (by omega)
  fits m c hc := fits_coordinates (r:=9) residueMap21 residueMap21_valid (by decide) (by decide) _ hc (referenceScalar9 m)
  lastBound := by decide

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N0Details
end SourceSortedClass21N0Details
open SourceSortedClass21N0Details

private noncomputable def SourceSortedClass21N0Details.batches : LayoutBatches grid21 bandLayout524288 0 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N0Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=0) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N0Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N0Details.signsCertificate.down

theorem sorted_class21_0 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 0) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N1Details
end SourceSortedClass21N1Details
open SourceSortedClass21N1Details

private noncomputable def SourceSortedClass21N1Details.batches : LayoutBatches grid21 bandLayout524288 1 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N1Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=1) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N1Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N1Details.signsCertificate.down

theorem sorted_class21_1 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 1) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N10Details
end SourceSortedClass21N10Details
open SourceSortedClass21N10Details

private noncomputable def SourceSortedClass21N10Details.batches : LayoutBatches grid21 bandLayout524288 10 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N10Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=10) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N10Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N10Details.signsCertificate.down

theorem sorted_class21_10 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 10) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N11Details
end SourceSortedClass21N11Details
open SourceSortedClass21N11Details

private noncomputable def SourceSortedClass21N11Details.batches : LayoutBatches grid21 bandLayout524288 11 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N11Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=11) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N11Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N11Details.signsCertificate.down

theorem sorted_class21_11 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 11) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N2Details
end SourceSortedClass21N2Details
open SourceSortedClass21N2Details

private noncomputable def SourceSortedClass21N2Details.batches : LayoutBatches grid21 bandLayout524288 2 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N2Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=2) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N2Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N2Details.signsCertificate.down

theorem sorted_class21_2 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 2) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N3Details
end SourceSortedClass21N3Details
open SourceSortedClass21N3Details

private noncomputable def SourceSortedClass21N3Details.batches : LayoutBatches grid21 bandLayout524288 3 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N3Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=3) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N3Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N3Details.signsCertificate.down

theorem sorted_class21_3 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 3) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N4Details
end SourceSortedClass21N4Details
open SourceSortedClass21N4Details

private noncomputable def SourceSortedClass21N4Details.batches : LayoutBatches grid21 bandLayout524288 4 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N4Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=4) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N4Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N4Details.signsCertificate.down

theorem sorted_class21_4 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 4) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N5Details
end SourceSortedClass21N5Details
open SourceSortedClass21N5Details

private noncomputable def SourceSortedClass21N5Details.batches : LayoutBatches grid21 bandLayout524288 5 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N5Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=5) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N5Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N5Details.signsCertificate.down

theorem sorted_class21_5 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 5) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N6Details
end SourceSortedClass21N6Details
open SourceSortedClass21N6Details

private noncomputable def SourceSortedClass21N6Details.batches : LayoutBatches grid21 bandLayout524288 6 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N6Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=6) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N6Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N6Details.signsCertificate.down

theorem sorted_class21_6 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 6) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N7Details
end SourceSortedClass21N7Details
open SourceSortedClass21N7Details

private noncomputable def SourceSortedClass21N7Details.batches : LayoutBatches grid21 bandLayout524288 7 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N7Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=7) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N7Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N7Details.signsCertificate.down

theorem sorted_class21_7 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 7) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N8Details
end SourceSortedClass21N8Details
open SourceSortedClass21N8Details

private noncomputable def SourceSortedClass21N8Details.batches : LayoutBatches grid21 bandLayout524288 8 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N8Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=8) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N8Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N8Details.signsCertificate.down

theorem sorted_class21_8 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 8) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass21N9Details
end SourceSortedClass21N9Details
open SourceSortedClass21N9Details

private noncomputable def SourceSortedClass21N9Details.batches : LayoutBatches grid21 bandLayout524288 9 :=
  buildLayoutBatch shape21 family21 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass21N9Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=9) shape21 family21 (by decide) p s u (savedPhase21 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass21N9Details.signs : ∀ p s u, FastGridCheck batches 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset p s u := SourceSortedClass21N9Details.signsCertificate.down

theorem sorted_class21_9 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 (grid21.group.residue 9) n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks21 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape21 scanRoom21 batches (by decide) 12 191 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedBand21Details
end SourceSortedBand21Details
open SourceSortedBand21Details

private theorem SourceSortedBand21Details.fullBandForIndex21 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    ∀ i : ℕ, i < 12 → |FiniteBand.psi 21 (grid21.group.residue i) n - (n : ℝ)/(21 : ℕ).totient| ≤ 4*Real.sqrt n
  | 0, _ => sorted_class21_0 hl hu
  | 1, _ => sorted_class21_1 hl hu
  | 2, _ => sorted_class21_2 hl hu
  | 3, _ => sorted_class21_3 hl hu
  | 4, _ => sorted_class21_4 hl hu
  | 5, _ => sorted_class21_5 hl hu
  | 6, _ => sorted_class21_6 hl hu
  | 7, _ => sorted_class21_7 hl hu
  | 8, _ => sorted_class21_8 hl hu
  | 9, _ => sorted_class21_9 hl hu
  | 10, _ => sorted_class21_10 hl hu
  | 11, _ => sorted_class21_11 hl hu
  | i+12, h => False.elim (by omega)

theorem band21 {a n : ℕ} (ha : a < 21) (hc : a.Coprime 21) (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 21 a n-(n:ℝ)/(21:ℕ).totient|≤4*Real.sqrt n := by
  obtain ⟨fits,unique,_⟩ := residueMap21_valid ⟨a,ha⟩ hc
  let c : Fin 12 := ⟨residueMap21.lookup a,fits⟩
  have key : a=grid21.group.residue c.val := (unique c).mpr rfl
  rw [key]
  exact fullBandForIndex21 hl hu c.val c.isLt

end Goldbach.SmallCompositeAP.SortedRows
end

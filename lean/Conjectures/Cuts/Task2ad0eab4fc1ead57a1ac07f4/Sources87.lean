import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources12
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources127
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources30
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources51
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources58
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources65
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources75
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources78

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D3C21 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 3) 21 cyclotomicSamples39D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D3C22 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 3) 22 cyclotomicSamples39D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D3C23 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 3) 23 cyclotomicSamples39D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D3C6 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 3) 6 cyclotomicSamples39D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D3C7 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 3) 7 cyclotomicSamples39D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D3C8 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 3) 8 cyclotomicSamples39D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D3C9 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 3) 9 cyclotomicSamples39D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D3C10 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 3) 10 cyclotomicSamples39D3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D3C11 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 3) 11 cyclotomicSamples39D3)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow39D3 : GridRow grid39 3 :=
  memoGridRow cyclotomicProduct39D3 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn39D3C0
    | ⟨1, _⟩ => cyclotomicColumn39D3C1
    | ⟨2, _⟩ => cyclotomicColumn39D3C2
    | ⟨3, _⟩ => cyclotomicColumn39D3C3
    | ⟨4, _⟩ => cyclotomicColumn39D3C4
    | ⟨5, _⟩ => cyclotomicColumn39D3C5
    | ⟨6, _⟩ => cyclotomicColumn39D3C6
    | ⟨7, _⟩ => cyclotomicColumn39D3C7
    | ⟨8, _⟩ => cyclotomicColumn39D3C8
    | ⟨9, _⟩ => cyclotomicColumn39D3C9
    | ⟨10, _⟩ => cyclotomicColumn39D3C10
    | ⟨11, _⟩ => cyclotomicColumn39D3C11
    | ⟨12, _⟩ => cyclotomicColumn39D3C12
    | ⟨13, _⟩ => cyclotomicColumn39D3C13
    | ⟨14, _⟩ => cyclotomicColumn39D3C14
    | ⟨15, _⟩ => cyclotomicColumn39D3C15
    | ⟨16, _⟩ => cyclotomicColumn39D3C16
    | ⟨17, _⟩ => cyclotomicColumn39D3C17
    | ⟨18, _⟩ => cyclotomicColumn39D3C18
    | ⟨19, _⟩ => cyclotomicColumn39D3C19
    | ⟨20, _⟩ => cyclotomicColumn39D3C20
    | ⟨21, _⟩ => cyclotomicColumn39D3C21
    | ⟨22, _⟩ => cyclotomicColumn39D3C22
    | ⟨23, _⟩ => cyclotomicColumn39D3C23
    | ⟨k+24, hk⟩ => False.elim (by change k+24 < 24 at hk; omega))

noncomputable def row39_3 : GridRow grid39 3 := cyclotomicRow39D3

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint39D5 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic39.plan (26*gridSpan grid39 5) t row39_2.data row39_3.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint39D6 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic39.plan (26*gridSpan grid39 6) t row39_3.data row39_3.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint39D7 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic39.plan (26*gridSpan grid39 7) t row39_3.data row39_4.data false

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T0 := savedNatural (cyclotomicPoint39D5 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T1 := savedNatural (cyclotomicPoint39D5 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T2 := savedNatural (cyclotomicPoint39D5 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T12 := savedNatural (cyclotomicPoint39D5 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T13 := savedNatural (cyclotomicPoint39D5 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T14 := savedNatural (cyclotomicPoint39D5 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T15 := savedNatural (cyclotomicPoint39D5 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T16 := savedNatural (cyclotomicPoint39D5 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T17 := savedNatural (cyclotomicPoint39D5 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T18 := savedNatural (cyclotomicPoint39D5 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T19 := savedNatural (cyclotomicPoint39D5 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T20 := savedNatural (cyclotomicPoint39D5 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T21 := savedNatural (cyclotomicPoint39D5 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T22 := savedNatural (cyclotomicPoint39D5 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T23 := savedNatural (cyclotomicPoint39D5 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T24 := savedNatural (cyclotomicPoint39D5 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T25 := savedNatural (cyclotomicPoint39D5 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T26 := savedNatural (cyclotomicPoint39D5 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T27 := savedNatural (cyclotomicPoint39D5 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T28 := savedNatural (cyclotomicPoint39D5 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T29 := savedNatural (cyclotomicPoint39D5 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T3 := savedNatural (cyclotomicPoint39D5 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T4 := savedNatural (cyclotomicPoint39D5 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T5 := savedNatural (cyclotomicPoint39D5 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T30 := savedNatural (cyclotomicPoint39D5 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T31 := savedNatural (cyclotomicPoint39D5 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T32 := savedNatural (cyclotomicPoint39D5 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T33 := savedNatural (cyclotomicPoint39D5 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T34 := savedNatural (cyclotomicPoint39D5 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T35 := savedNatural (cyclotomicPoint39D5 35)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T6 := savedNatural (cyclotomicPoint39D5 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T7 := savedNatural (cyclotomicPoint39D5 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T8 := savedNatural (cyclotomicPoint39D5 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T9 := savedNatural (cyclotomicPoint39D5 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T10 := savedNatural (cyclotomicPoint39D5 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D5T11 := savedNatural (cyclotomicPoint39D5 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T0 := savedNatural (cyclotomicPoint39D6 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T1 := savedNatural (cyclotomicPoint39D6 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T2 := savedNatural (cyclotomicPoint39D6 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T12 := savedNatural (cyclotomicPoint39D6 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T13 := savedNatural (cyclotomicPoint39D6 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T14 := savedNatural (cyclotomicPoint39D6 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T15 := savedNatural (cyclotomicPoint39D6 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T16 := savedNatural (cyclotomicPoint39D6 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T17 := savedNatural (cyclotomicPoint39D6 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T18 := savedNatural (cyclotomicPoint39D6 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T19 := savedNatural (cyclotomicPoint39D6 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T20 := savedNatural (cyclotomicPoint39D6 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T21 := savedNatural (cyclotomicPoint39D6 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T22 := savedNatural (cyclotomicPoint39D6 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T23 := savedNatural (cyclotomicPoint39D6 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T24 := savedNatural (cyclotomicPoint39D6 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T25 := savedNatural (cyclotomicPoint39D6 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T26 := savedNatural (cyclotomicPoint39D6 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T27 := savedNatural (cyclotomicPoint39D6 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T28 := savedNatural (cyclotomicPoint39D6 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T29 := savedNatural (cyclotomicPoint39D6 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T3 := savedNatural (cyclotomicPoint39D6 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T4 := savedNatural (cyclotomicPoint39D6 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T5 := savedNatural (cyclotomicPoint39D6 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T30 := savedNatural (cyclotomicPoint39D6 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T31 := savedNatural (cyclotomicPoint39D6 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T32 := savedNatural (cyclotomicPoint39D6 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T33 := savedNatural (cyclotomicPoint39D6 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T34 := savedNatural (cyclotomicPoint39D6 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T35 := savedNatural (cyclotomicPoint39D6 35)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T6 := savedNatural (cyclotomicPoint39D6 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T7 := savedNatural (cyclotomicPoint39D6 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T8 := savedNatural (cyclotomicPoint39D6 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T9 := savedNatural (cyclotomicPoint39D6 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T10 := savedNatural (cyclotomicPoint39D6 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D6T11 := savedNatural (cyclotomicPoint39D6 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T0 := savedNatural (cyclotomicPoint39D7 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T1 := savedNatural (cyclotomicPoint39D7 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T2 := savedNatural (cyclotomicPoint39D7 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T12 := savedNatural (cyclotomicPoint39D7 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T13 := savedNatural (cyclotomicPoint39D7 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T14 := savedNatural (cyclotomicPoint39D7 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T15 := savedNatural (cyclotomicPoint39D7 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T16 := savedNatural (cyclotomicPoint39D7 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T17 := savedNatural (cyclotomicPoint39D7 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T18 := savedNatural (cyclotomicPoint39D7 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T19 := savedNatural (cyclotomicPoint39D7 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T20 := savedNatural (cyclotomicPoint39D7 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T21 := savedNatural (cyclotomicPoint39D7 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T22 := savedNatural (cyclotomicPoint39D7 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T23 := savedNatural (cyclotomicPoint39D7 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T24 := savedNatural (cyclotomicPoint39D7 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T25 := savedNatural (cyclotomicPoint39D7 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T26 := savedNatural (cyclotomicPoint39D7 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T27 := savedNatural (cyclotomicPoint39D7 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T28 := savedNatural (cyclotomicPoint39D7 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T29 := savedNatural (cyclotomicPoint39D7 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T3 := savedNatural (cyclotomicPoint39D7 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T4 := savedNatural (cyclotomicPoint39D7 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T5 := savedNatural (cyclotomicPoint39D7 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T30 := savedNatural (cyclotomicPoint39D7 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T31 := savedNatural (cyclotomicPoint39D7 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T32 := savedNatural (cyclotomicPoint39D7 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T33 := savedNatural (cyclotomicPoint39D7 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T34 := savedNatural (cyclotomicPoint39D7 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T35 := savedNatural (cyclotomicPoint39D7 35)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T6 := savedNatural (cyclotomicPoint39D7 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T7 := savedNatural (cyclotomicPoint39D7 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T8 := savedNatural (cyclotomicPoint39D7 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T9 := savedNatural (cyclotomicPoint39D7 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T10 := savedNatural (cyclotomicPoint39D7 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue39D7T11 := savedNatural (cyclotomicPoint39D7 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples39D5 : ℕ → ℕ
  | 0 => cyclotomicValue39D5T0.val
  | 1 => cyclotomicValue39D5T1.val
  | 2 => cyclotomicValue39D5T2.val
  | 3 => cyclotomicValue39D5T3.val
  | 4 => cyclotomicValue39D5T4.val
  | 5 => cyclotomicValue39D5T5.val
  | 6 => cyclotomicValue39D5T6.val
  | 7 => cyclotomicValue39D5T7.val
  | 8 => cyclotomicValue39D5T8.val
  | 9 => cyclotomicValue39D5T9.val
  | 10 => cyclotomicValue39D5T10.val
  | 11 => cyclotomicValue39D5T11.val
  | 12 => cyclotomicValue39D5T12.val
  | 13 => cyclotomicValue39D5T13.val
  | 14 => cyclotomicValue39D5T14.val
  | 15 => cyclotomicValue39D5T15.val
  | 16 => cyclotomicValue39D5T16.val
  | 17 => cyclotomicValue39D5T17.val
  | 18 => cyclotomicValue39D5T18.val
  | 19 => cyclotomicValue39D5T19.val
  | 20 => cyclotomicValue39D5T20.val
  | 21 => cyclotomicValue39D5T21.val
  | 22 => cyclotomicValue39D5T22.val
  | 23 => cyclotomicValue39D5T23.val
  | 24 => cyclotomicValue39D5T24.val
  | 25 => cyclotomicValue39D5T25.val
  | 26 => cyclotomicValue39D5T26.val
  | 27 => cyclotomicValue39D5T27.val
  | 28 => cyclotomicValue39D5T28.val
  | 29 => cyclotomicValue39D5T29.val
  | 30 => cyclotomicValue39D5T30.val
  | 31 => cyclotomicValue39D5T31.val
  | 32 => cyclotomicValue39D5T32.val
  | 33 => cyclotomicValue39D5T33.val
  | 34 => cyclotomicValue39D5T34.val
  | 35 => cyclotomicValue39D5T35.val
  | _ => 0

private theorem storedPoints39D5 : ∀ t : Fin 36, cyclotomicSamples39D5 t.val = cyclotomicPoint39D5 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue39D5T0.property
    | ⟨1, _⟩ => cyclotomicValue39D5T1.property
    | ⟨2, _⟩ => cyclotomicValue39D5T2.property
    | ⟨3, _⟩ => cyclotomicValue39D5T3.property
    | ⟨4, _⟩ => cyclotomicValue39D5T4.property
    | ⟨5, _⟩ => cyclotomicValue39D5T5.property
    | ⟨6, _⟩ => cyclotomicValue39D5T6.property
    | ⟨7, _⟩ => cyclotomicValue39D5T7.property
    | ⟨8, _⟩ => cyclotomicValue39D5T8.property
    | ⟨9, _⟩ => cyclotomicValue39D5T9.property
    | ⟨10, _⟩ => cyclotomicValue39D5T10.property
    | ⟨11, _⟩ => cyclotomicValue39D5T11.property
    | ⟨12, _⟩ => cyclotomicValue39D5T12.property
    | ⟨13, _⟩ => cyclotomicValue39D5T13.property
    | ⟨14, _⟩ => cyclotomicValue39D5T14.property
    | ⟨15, _⟩ => cyclotomicValue39D5T15.property
    | ⟨16, _⟩ => cyclotomicValue39D5T16.property
    | ⟨17, _⟩ => cyclotomicValue39D5T17.property
    | ⟨18, _⟩ => cyclotomicValue39D5T18.property
    | ⟨19, _⟩ => cyclotomicValue39D5T19.property
    | ⟨20, _⟩ => cyclotomicValue39D5T20.property
    | ⟨21, _⟩ => cyclotomicValue39D5T21.property
    | ⟨22, _⟩ => cyclotomicValue39D5T22.property
    | ⟨23, _⟩ => cyclotomicValue39D5T23.property
    | ⟨24, _⟩ => cyclotomicValue39D5T24.property
    | ⟨25, _⟩ => cyclotomicValue39D5T25.property
    | ⟨26, _⟩ => cyclotomicValue39D5T26.property
    | ⟨27, _⟩ => cyclotomicValue39D5T27.property
    | ⟨28, _⟩ => cyclotomicValue39D5T28.property
    | ⟨29, _⟩ => cyclotomicValue39D5T29.property
    | ⟨30, _⟩ => cyclotomicValue39D5T30.property
    | ⟨31, _⟩ => cyclotomicValue39D5T31.property
    | ⟨32, _⟩ => cyclotomicValue39D5T32.property
    | ⟨33, _⟩ => cyclotomicValue39D5T33.property
    | ⟨34, _⟩ => cyclotomicValue39D5T34.property
    | ⟨35, _⟩ => cyclotomicValue39D5T35.property
    | ⟨k+36, hk⟩ => False.elim (by change k+36 < 36 at hk; omega)

noncomputable def cyclotomicProduct39D5 : GridRow grid39 5 :=
  GroupProduct.signedRow (grid:=grid39) (a:=2) (b:=3) Cyclotomic39.plan row39_2 row39_3 false (by intro h; cases h) cyclotomicSamples39D5 (fun t ht => storedPoints39D5 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples39D6 : ℕ → ℕ
  | 0 => cyclotomicValue39D6T0.val
  | 1 => cyclotomicValue39D6T1.val
  | 2 => cyclotomicValue39D6T2.val
  | 3 => cyclotomicValue39D6T3.val
  | 4 => cyclotomicValue39D6T4.val
  | 5 => cyclotomicValue39D6T5.val
  | 6 => cyclotomicValue39D6T6.val
  | 7 => cyclotomicValue39D6T7.val
  | 8 => cyclotomicValue39D6T8.val
  | 9 => cyclotomicValue39D6T9.val
  | 10 => cyclotomicValue39D6T10.val
  | 11 => cyclotomicValue39D6T11.val
  | 12 => cyclotomicValue39D6T12.val
  | 13 => cyclotomicValue39D6T13.val
  | 14 => cyclotomicValue39D6T14.val
  | 15 => cyclotomicValue39D6T15.val
  | 16 => cyclotomicValue39D6T16.val
  | 17 => cyclotomicValue39D6T17.val
  | 18 => cyclotomicValue39D6T18.val
  | 19 => cyclotomicValue39D6T19.val
  | 20 => cyclotomicValue39D6T20.val
  | 21 => cyclotomicValue39D6T21.val
  | 22 => cyclotomicValue39D6T22.val
  | 23 => cyclotomicValue39D6T23.val
  | 24 => cyclotomicValue39D6T24.val
  | 25 => cyclotomicValue39D6T25.val
  | 26 => cyclotomicValue39D6T26.val
  | 27 => cyclotomicValue39D6T27.val
  | 28 => cyclotomicValue39D6T28.val
  | 29 => cyclotomicValue39D6T29.val
  | 30 => cyclotomicValue39D6T30.val
  | 31 => cyclotomicValue39D6T31.val
  | 32 => cyclotomicValue39D6T32.val
  | 33 => cyclotomicValue39D6T33.val
  | 34 => cyclotomicValue39D6T34.val
  | 35 => cyclotomicValue39D6T35.val
  | _ => 0

private theorem storedPoints39D6 : ∀ t : Fin 36, cyclotomicSamples39D6 t.val = cyclotomicPoint39D6 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue39D6T0.property
    | ⟨1, _⟩ => cyclotomicValue39D6T1.property
    | ⟨2, _⟩ => cyclotomicValue39D6T2.property
    | ⟨3, _⟩ => cyclotomicValue39D6T3.property
    | ⟨4, _⟩ => cyclotomicValue39D6T4.property
    | ⟨5, _⟩ => cyclotomicValue39D6T5.property
    | ⟨6, _⟩ => cyclotomicValue39D6T6.property
    | ⟨7, _⟩ => cyclotomicValue39D6T7.property
    | ⟨8, _⟩ => cyclotomicValue39D6T8.property
    | ⟨9, _⟩ => cyclotomicValue39D6T9.property
    | ⟨10, _⟩ => cyclotomicValue39D6T10.property
    | ⟨11, _⟩ => cyclotomicValue39D6T11.property
    | ⟨12, _⟩ => cyclotomicValue39D6T12.property
    | ⟨13, _⟩ => cyclotomicValue39D6T13.property
    | ⟨14, _⟩ => cyclotomicValue39D6T14.property
    | ⟨15, _⟩ => cyclotomicValue39D6T15.property
    | ⟨16, _⟩ => cyclotomicValue39D6T16.property
    | ⟨17, _⟩ => cyclotomicValue39D6T17.property
    | ⟨18, _⟩ => cyclotomicValue39D6T18.property
    | ⟨19, _⟩ => cyclotomicValue39D6T19.property
    | ⟨20, _⟩ => cyclotomicValue39D6T20.property
    | ⟨21, _⟩ => cyclotomicValue39D6T21.property
    | ⟨22, _⟩ => cyclotomicValue39D6T22.property
    | ⟨23, _⟩ => cyclotomicValue39D6T23.property
    | ⟨24, _⟩ => cyclotomicValue39D6T24.property
    | ⟨25, _⟩ => cyclotomicValue39D6T25.property
    | ⟨26, _⟩ => cyclotomicValue39D6T26.property
    | ⟨27, _⟩ => cyclotomicValue39D6T27.property
    | ⟨28, _⟩ => cyclotomicValue39D6T28.property
    | ⟨29, _⟩ => cyclotomicValue39D6T29.property
    | ⟨30, _⟩ => cyclotomicValue39D6T30.property
    | ⟨31, _⟩ => cyclotomicValue39D6T31.property
    | ⟨32, _⟩ => cyclotomicValue39D6T32.property
    | ⟨33, _⟩ => cyclotomicValue39D6T33.property
    | ⟨34, _⟩ => cyclotomicValue39D6T34.property
    | ⟨35, _⟩ => cyclotomicValue39D6T35.property
    | ⟨k+36, hk⟩ => False.elim (by change k+36 < 36 at hk; omega)

noncomputable def cyclotomicProduct39D6 : GridRow grid39 6 :=
  GroupProduct.signedRow (grid:=grid39) (a:=3) (b:=3) Cyclotomic39.plan row39_3 row39_3 true (fun _ => rfl) cyclotomicSamples39D6 (fun t ht => storedPoints39D6 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples39D7 : ℕ → ℕ
  | 0 => cyclotomicValue39D7T0.val
  | 1 => cyclotomicValue39D7T1.val
  | 2 => cyclotomicValue39D7T2.val
  | 3 => cyclotomicValue39D7T3.val
  | 4 => cyclotomicValue39D7T4.val
  | 5 => cyclotomicValue39D7T5.val
  | 6 => cyclotomicValue39D7T6.val
  | 7 => cyclotomicValue39D7T7.val
  | 8 => cyclotomicValue39D7T8.val
  | 9 => cyclotomicValue39D7T9.val
  | 10 => cyclotomicValue39D7T10.val
  | 11 => cyclotomicValue39D7T11.val
  | 12 => cyclotomicValue39D7T12.val
  | 13 => cyclotomicValue39D7T13.val
  | 14 => cyclotomicValue39D7T14.val
  | 15 => cyclotomicValue39D7T15.val
  | 16 => cyclotomicValue39D7T16.val
  | 17 => cyclotomicValue39D7T17.val
  | 18 => cyclotomicValue39D7T18.val
  | 19 => cyclotomicValue39D7T19.val
  | 20 => cyclotomicValue39D7T20.val
  | 21 => cyclotomicValue39D7T21.val
  | 22 => cyclotomicValue39D7T22.val
  | 23 => cyclotomicValue39D7T23.val
  | 24 => cyclotomicValue39D7T24.val
  | 25 => cyclotomicValue39D7T25.val
  | 26 => cyclotomicValue39D7T26.val
  | 27 => cyclotomicValue39D7T27.val
  | 28 => cyclotomicValue39D7T28.val
  | 29 => cyclotomicValue39D7T29.val
  | 30 => cyclotomicValue39D7T30.val
  | 31 => cyclotomicValue39D7T31.val
  | 32 => cyclotomicValue39D7T32.val
  | 33 => cyclotomicValue39D7T33.val
  | 34 => cyclotomicValue39D7T34.val
  | 35 => cyclotomicValue39D7T35.val
  | _ => 0

private theorem storedPoints39D7 : ∀ t : Fin 36, cyclotomicSamples39D7 t.val = cyclotomicPoint39D7 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue39D7T0.property
    | ⟨1, _⟩ => cyclotomicValue39D7T1.property
    | ⟨2, _⟩ => cyclotomicValue39D7T2.property
    | ⟨3, _⟩ => cyclotomicValue39D7T3.property
    | ⟨4, _⟩ => cyclotomicValue39D7T4.property
    | ⟨5, _⟩ => cyclotomicValue39D7T5.property
    | ⟨6, _⟩ => cyclotomicValue39D7T6.property
    | ⟨7, _⟩ => cyclotomicValue39D7T7.property
    | ⟨8, _⟩ => cyclotomicValue39D7T8.property
    | ⟨9, _⟩ => cyclotomicValue39D7T9.property
    | ⟨10, _⟩ => cyclotomicValue39D7T10.property
    | ⟨11, _⟩ => cyclotomicValue39D7T11.property
    | ⟨12, _⟩ => cyclotomicValue39D7T12.property
    | ⟨13, _⟩ => cyclotomicValue39D7T13.property
    | ⟨14, _⟩ => cyclotomicValue39D7T14.property
    | ⟨15, _⟩ => cyclotomicValue39D7T15.property
    | ⟨16, _⟩ => cyclotomicValue39D7T16.property
    | ⟨17, _⟩ => cyclotomicValue39D7T17.property
    | ⟨18, _⟩ => cyclotomicValue39D7T18.property
    | ⟨19, _⟩ => cyclotomicValue39D7T19.property
    | ⟨20, _⟩ => cyclotomicValue39D7T20.property
    | ⟨21, _⟩ => cyclotomicValue39D7T21.property
    | ⟨22, _⟩ => cyclotomicValue39D7T22.property
    | ⟨23, _⟩ => cyclotomicValue39D7T23.property
    | ⟨24, _⟩ => cyclotomicValue39D7T24.property
    | ⟨25, _⟩ => cyclotomicValue39D7T25.property
    | ⟨26, _⟩ => cyclotomicValue39D7T26.property
    | ⟨27, _⟩ => cyclotomicValue39D7T27.property
    | ⟨28, _⟩ => cyclotomicValue39D7T28.property
    | ⟨29, _⟩ => cyclotomicValue39D7T29.property
    | ⟨30, _⟩ => cyclotomicValue39D7T30.property
    | ⟨31, _⟩ => cyclotomicValue39D7T31.property
    | ⟨32, _⟩ => cyclotomicValue39D7T32.property
    | ⟨33, _⟩ => cyclotomicValue39D7T33.property
    | ⟨34, _⟩ => cyclotomicValue39D7T34.property
    | ⟨35, _⟩ => cyclotomicValue39D7T35.property
    | ⟨k+36, hk⟩ => False.elim (by change k+36 < 36 at hk; omega)

noncomputable def cyclotomicProduct39D7 : GridRow grid39 7 :=
  GroupProduct.signedRow (grid:=grid39) (a:=3) (b:=4) Cyclotomic39.plan row39_3 row39_4 false (by intro h; cases h) cyclotomicSamples39D7 (fun t ht => storedPoints39D7 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C0 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 0 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C1 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 1 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C2 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 2 cyclotomicSamples39D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C12 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 12 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C13 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 13 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C14 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 14 cyclotomicSamples39D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C15 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 15 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C16 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 16 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C17 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 17 cyclotomicSamples39D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C18 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 18 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C19 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 19 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C20 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 20 cyclotomicSamples39D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C21 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 21 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C22 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 22 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C23 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 23 cyclotomicSamples39D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C3 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 3 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C4 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 4 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C5 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 5 cyclotomicSamples39D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C6 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 6 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C7 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 7 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C8 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 8 cyclotomicSamples39D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C9 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 9 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C10 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 10 cyclotomicSamples39D5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D5C11 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 5) 11 cyclotomicSamples39D5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C0 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 0 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C1 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 1 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C2 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 2 cyclotomicSamples39D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C12 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 12 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C13 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 13 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C14 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 14 cyclotomicSamples39D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C15 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 15 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C16 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 16 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C17 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 17 cyclotomicSamples39D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C18 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 18 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C19 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 19 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C20 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 20 cyclotomicSamples39D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C21 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 21 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C22 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 22 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C23 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 23 cyclotomicSamples39D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C3 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 3 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C4 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 4 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C5 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 5 cyclotomicSamples39D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C6 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 6 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C7 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 7 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C8 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 8 cyclotomicSamples39D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C9 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 9 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C10 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 10 cyclotomicSamples39D6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D6C11 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 6) 11 cyclotomicSamples39D6)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C0 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 0 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C1 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 1 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C2 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 2 cyclotomicSamples39D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C12 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 12 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C13 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 13 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C14 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 14 cyclotomicSamples39D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C15 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 15 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C16 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 16 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C17 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 17 cyclotomicSamples39D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C18 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 18 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C19 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 19 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C20 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 20 cyclotomicSamples39D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C21 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 21 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C22 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 22 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C23 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 23 cyclotomicSamples39D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C3 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 3 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C4 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 4 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C5 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 5 cyclotomicSamples39D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C6 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 6 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C7 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 7 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C8 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 8 cyclotomicSamples39D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C9 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 9 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C10 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 10 cyclotomicSamples39D7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn39D7C11 := savedNatural (GroupProduct.signedResult Cyclotomic39.plan (26*gridSpan grid39 7) 11 cyclotomicSamples39D7)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow39D5 : GridRow grid39 5 :=
  memoGridRow cyclotomicProduct39D5 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn39D5C0
    | ⟨1, _⟩ => cyclotomicColumn39D5C1
    | ⟨2, _⟩ => cyclotomicColumn39D5C2
    | ⟨3, _⟩ => cyclotomicColumn39D5C3
    | ⟨4, _⟩ => cyclotomicColumn39D5C4
    | ⟨5, _⟩ => cyclotomicColumn39D5C5
    | ⟨6, _⟩ => cyclotomicColumn39D5C6
    | ⟨7, _⟩ => cyclotomicColumn39D5C7
    | ⟨8, _⟩ => cyclotomicColumn39D5C8
    | ⟨9, _⟩ => cyclotomicColumn39D5C9
    | ⟨10, _⟩ => cyclotomicColumn39D5C10
    | ⟨11, _⟩ => cyclotomicColumn39D5C11
    | ⟨12, _⟩ => cyclotomicColumn39D5C12
    | ⟨13, _⟩ => cyclotomicColumn39D5C13
    | ⟨14, _⟩ => cyclotomicColumn39D5C14
    | ⟨15, _⟩ => cyclotomicColumn39D5C15
    | ⟨16, _⟩ => cyclotomicColumn39D5C16
    | ⟨17, _⟩ => cyclotomicColumn39D5C17
    | ⟨18, _⟩ => cyclotomicColumn39D5C18
    | ⟨19, _⟩ => cyclotomicColumn39D5C19
    | ⟨20, _⟩ => cyclotomicColumn39D5C20
    | ⟨21, _⟩ => cyclotomicColumn39D5C21
    | ⟨22, _⟩ => cyclotomicColumn39D5C22
    | ⟨23, _⟩ => cyclotomicColumn39D5C23
    | ⟨k+24, hk⟩ => False.elim (by change k+24 < 24 at hk; omega))

noncomputable def row39_5 : GridRow grid39 5 := cyclotomicRow39D5

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow39D6 : GridRow grid39 6 :=
  memoGridRow cyclotomicProduct39D6 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn39D6C0
    | ⟨1, _⟩ => cyclotomicColumn39D6C1
    | ⟨2, _⟩ => cyclotomicColumn39D6C2
    | ⟨3, _⟩ => cyclotomicColumn39D6C3
    | ⟨4, _⟩ => cyclotomicColumn39D6C4
    | ⟨5, _⟩ => cyclotomicColumn39D6C5
    | ⟨6, _⟩ => cyclotomicColumn39D6C6
    | ⟨7, _⟩ => cyclotomicColumn39D6C7
    | ⟨8, _⟩ => cyclotomicColumn39D6C8
    | ⟨9, _⟩ => cyclotomicColumn39D6C9
    | ⟨10, _⟩ => cyclotomicColumn39D6C10
    | ⟨11, _⟩ => cyclotomicColumn39D6C11
    | ⟨12, _⟩ => cyclotomicColumn39D6C12
    | ⟨13, _⟩ => cyclotomicColumn39D6C13
    | ⟨14, _⟩ => cyclotomicColumn39D6C14
    | ⟨15, _⟩ => cyclotomicColumn39D6C15
    | ⟨16, _⟩ => cyclotomicColumn39D6C16
    | ⟨17, _⟩ => cyclotomicColumn39D6C17
    | ⟨18, _⟩ => cyclotomicColumn39D6C18
    | ⟨19, _⟩ => cyclotomicColumn39D6C19
    | ⟨20, _⟩ => cyclotomicColumn39D6C20
    | ⟨21, _⟩ => cyclotomicColumn39D6C21
    | ⟨22, _⟩ => cyclotomicColumn39D6C22
    | ⟨23, _⟩ => cyclotomicColumn39D6C23
    | ⟨k+24, hk⟩ => False.elim (by change k+24 < 24 at hk; omega))

noncomputable def row39_6 : GridRow grid39 6 := cyclotomicRow39D6

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicRow39D7 : GridRow grid39 7 :=
  memoGridRow cyclotomicProduct39D7 (
  fun
    | ⟨0, _⟩ => cyclotomicColumn39D7C0
    | ⟨1, _⟩ => cyclotomicColumn39D7C1
    | ⟨2, _⟩ => cyclotomicColumn39D7C2
    | ⟨3, _⟩ => cyclotomicColumn39D7C3
    | ⟨4, _⟩ => cyclotomicColumn39D7C4
    | ⟨5, _⟩ => cyclotomicColumn39D7C5
    | ⟨6, _⟩ => cyclotomicColumn39D7C6
    | ⟨7, _⟩ => cyclotomicColumn39D7C7
    | ⟨8, _⟩ => cyclotomicColumn39D7C8
    | ⟨9, _⟩ => cyclotomicColumn39D7C9
    | ⟨10, _⟩ => cyclotomicColumn39D7C10
    | ⟨11, _⟩ => cyclotomicColumn39D7C11
    | ⟨12, _⟩ => cyclotomicColumn39D7C12
    | ⟨13, _⟩ => cyclotomicColumn39D7C13
    | ⟨14, _⟩ => cyclotomicColumn39D7C14
    | ⟨15, _⟩ => cyclotomicColumn39D7C15
    | ⟨16, _⟩ => cyclotomicColumn39D7C16
    | ⟨17, _⟩ => cyclotomicColumn39D7C17
    | ⟨18, _⟩ => cyclotomicColumn39D7C18
    | ⟨19, _⟩ => cyclotomicColumn39D7C19
    | ⟨20, _⟩ => cyclotomicColumn39D7C20
    | ⟨21, _⟩ => cyclotomicColumn39D7C21
    | ⟨22, _⟩ => cyclotomicColumn39D7C22
    | ⟨23, _⟩ => cyclotomicColumn39D7C23
    | ⟨k+24, hk⟩ => False.elim (by change k+24 < 24 at hk; omega))

noncomputable def row39_7 : GridRow grid39 7 := cyclotomicRow39D7

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

noncomputable def family39 : GridFamily grid39 where
  rows
    | ⟨0,_⟩ => row39_1
    | ⟨1,_⟩ => row39_2
    | ⟨2,_⟩ => row39_3
    | ⟨3,_⟩ => row39_4
    | ⟨4,_⟩ => row39_5
    | ⟨5,_⟩ => row39_6
    | ⟨6,_⟩ => row39_7
    | ⟨k+7,h⟩ => False.elim (by omega)
  fits m c hc := fits_coordinates (r:=25) residueMap39 residueMap39_valid (by decide) (by decide) _ hc (referenceScalar25 m)
  lastBound := by decide

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N0Details
end SourceSortedClass39N0Details
open SourceSortedClass39N0Details

private noncomputable def SourceSortedClass39N0Details.batches : LayoutBatches grid39 bandLayout262144 0 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N0Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=0) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N0Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N0Details.signsCertificate.down

theorem sorted_class39_0 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 0) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N1Details
end SourceSortedClass39N1Details
open SourceSortedClass39N1Details

private noncomputable def SourceSortedClass39N1Details.batches : LayoutBatches grid39 bandLayout262144 1 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N1Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=1) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N1Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N1Details.signsCertificate.down

theorem sorted_class39_1 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 1) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N10Details
end SourceSortedClass39N10Details
open SourceSortedClass39N10Details

private noncomputable def SourceSortedClass39N10Details.batches : LayoutBatches grid39 bandLayout262144 10 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N10Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=10) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N10Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N10Details.signsCertificate.down

theorem sorted_class39_10 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 10) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N11Details
end SourceSortedClass39N11Details
open SourceSortedClass39N11Details

private noncomputable def SourceSortedClass39N11Details.batches : LayoutBatches grid39 bandLayout262144 11 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N11Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=11) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N11Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N11Details.signsCertificate.down

theorem sorted_class39_11 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 11) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N12Details
end SourceSortedClass39N12Details
open SourceSortedClass39N12Details

private noncomputable def SourceSortedClass39N12Details.batches : LayoutBatches grid39 bandLayout262144 12 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N12Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=12) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N12Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N12Details.signsCertificate.down

theorem sorted_class39_12 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 12) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N13Details
end SourceSortedClass39N13Details
open SourceSortedClass39N13Details

private noncomputable def SourceSortedClass39N13Details.batches : LayoutBatches grid39 bandLayout262144 13 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N13Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=13) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N13Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N13Details.signsCertificate.down

theorem sorted_class39_13 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 13) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N14Details
end SourceSortedClass39N14Details
open SourceSortedClass39N14Details

private noncomputable def SourceSortedClass39N14Details.batches : LayoutBatches grid39 bandLayout262144 14 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N14Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=14) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N14Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N14Details.signsCertificate.down

theorem sorted_class39_14 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 14) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N15Details
end SourceSortedClass39N15Details
open SourceSortedClass39N15Details

private noncomputable def SourceSortedClass39N15Details.batches : LayoutBatches grid39 bandLayout262144 15 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N15Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=15) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N15Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N15Details.signsCertificate.down

theorem sorted_class39_15 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 15) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N16Details
end SourceSortedClass39N16Details
open SourceSortedClass39N16Details

private noncomputable def SourceSortedClass39N16Details.batches : LayoutBatches grid39 bandLayout262144 16 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N16Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=16) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N16Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N16Details.signsCertificate.down

theorem sorted_class39_16 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 16) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N17Details
end SourceSortedClass39N17Details
open SourceSortedClass39N17Details

private noncomputable def SourceSortedClass39N17Details.batches : LayoutBatches grid39 bandLayout262144 17 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N17Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=17) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N17Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N17Details.signsCertificate.down

theorem sorted_class39_17 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 17) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N18Details
end SourceSortedClass39N18Details
open SourceSortedClass39N18Details

private noncomputable def SourceSortedClass39N18Details.batches : LayoutBatches grid39 bandLayout262144 18 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N18Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=18) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N18Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N18Details.signsCertificate.down

theorem sorted_class39_18 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 18) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N19Details
end SourceSortedClass39N19Details
open SourceSortedClass39N19Details

private noncomputable def SourceSortedClass39N19Details.batches : LayoutBatches grid39 bandLayout262144 19 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N19Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=19) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N19Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N19Details.signsCertificate.down

theorem sorted_class39_19 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 19) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N2Details
end SourceSortedClass39N2Details
open SourceSortedClass39N2Details

private noncomputable def SourceSortedClass39N2Details.batches : LayoutBatches grid39 bandLayout262144 2 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N2Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=2) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N2Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N2Details.signsCertificate.down

theorem sorted_class39_2 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 2) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N20Details
end SourceSortedClass39N20Details
open SourceSortedClass39N20Details

private noncomputable def SourceSortedClass39N20Details.batches : LayoutBatches grid39 bandLayout262144 20 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N20Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=20) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N20Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N20Details.signsCertificate.down

theorem sorted_class39_20 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 20) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N21Details
end SourceSortedClass39N21Details
open SourceSortedClass39N21Details

private noncomputable def SourceSortedClass39N21Details.batches : LayoutBatches grid39 bandLayout262144 21 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N21Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=21) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N21Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N21Details.signsCertificate.down

theorem sorted_class39_21 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 21) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N22Details
end SourceSortedClass39N22Details
open SourceSortedClass39N22Details

private noncomputable def SourceSortedClass39N22Details.batches : LayoutBatches grid39 bandLayout262144 22 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N22Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=22) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N22Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N22Details.signsCertificate.down

theorem sorted_class39_22 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 22) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N23Details
end SourceSortedClass39N23Details
open SourceSortedClass39N23Details

private noncomputable def SourceSortedClass39N23Details.batches : LayoutBatches grid39 bandLayout262144 23 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N23Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=23) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N23Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N23Details.signsCertificate.down

theorem sorted_class39_23 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 23) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N3Details
end SourceSortedClass39N3Details
open SourceSortedClass39N3Details

private noncomputable def SourceSortedClass39N3Details.batches : LayoutBatches grid39 bandLayout262144 3 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N3Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=3) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N3Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N3Details.signsCertificate.down

theorem sorted_class39_3 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 3) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N4Details
end SourceSortedClass39N4Details
open SourceSortedClass39N4Details

private noncomputable def SourceSortedClass39N4Details.batches : LayoutBatches grid39 bandLayout262144 4 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N4Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=4) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N4Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N4Details.signsCertificate.down

theorem sorted_class39_4 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 4) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N5Details
end SourceSortedClass39N5Details
open SourceSortedClass39N5Details

private noncomputable def SourceSortedClass39N5Details.batches : LayoutBatches grid39 bandLayout262144 5 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N5Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=5) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N5Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N5Details.signsCertificate.down

theorem sorted_class39_5 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 5) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N6Details
end SourceSortedClass39N6Details
open SourceSortedClass39N6Details

private noncomputable def SourceSortedClass39N6Details.batches : LayoutBatches grid39 bandLayout262144 6 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N6Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=6) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N6Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N6Details.signsCertificate.down

theorem sorted_class39_6 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 6) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N7Details
end SourceSortedClass39N7Details
open SourceSortedClass39N7Details

private noncomputable def SourceSortedClass39N7Details.batches : LayoutBatches grid39 bandLayout262144 7 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N7Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=7) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N7Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N7Details.signsCertificate.down

theorem sorted_class39_7 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 7) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N8Details
end SourceSortedClass39N8Details
open SourceSortedClass39N8Details

private noncomputable def SourceSortedClass39N8Details.batches : LayoutBatches grid39 bandLayout262144 8 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N8Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=8) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N8Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N8Details.signsCertificate.down

theorem sorted_class39_8 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 8) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass39N9Details
end SourceSortedClass39N9Details
open SourceSortedClass39N9Details

private noncomputable def SourceSortedClass39N9Details.batches : LayoutBatches grid39 bandLayout262144 9 :=
  buildLayoutBatch shape39 family39 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass39N9Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=9) shape39 family39 (by decide) p s u (savedPhase39 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass39N9Details.signs : ∀ p s u, FastGridCheck batches 24 208 uniformTable39.slope uniformTable39.budget uniformTable39.offset p s u := SourceSortedClass39N9Details.signsCertificate.down

theorem sorted_class39_9 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 (grid39.group.residue 9) n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks39 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape39 scanRoom39 batches (by decide) 24 208 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedBand39Details
end SourceSortedBand39Details
open SourceSortedBand39Details

private theorem SourceSortedBand39Details.fullBandForIndex39 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    ∀ i : ℕ, i < 24 → |FiniteBand.psi 39 (grid39.group.residue i) n - (n : ℝ)/(39 : ℕ).totient| ≤ 4*Real.sqrt n
  | 0, _ => sorted_class39_0 hl hu
  | 1, _ => sorted_class39_1 hl hu
  | 2, _ => sorted_class39_2 hl hu
  | 3, _ => sorted_class39_3 hl hu
  | 4, _ => sorted_class39_4 hl hu
  | 5, _ => sorted_class39_5 hl hu
  | 6, _ => sorted_class39_6 hl hu
  | 7, _ => sorted_class39_7 hl hu
  | 8, _ => sorted_class39_8 hl hu
  | 9, _ => sorted_class39_9 hl hu
  | 10, _ => sorted_class39_10 hl hu
  | 11, _ => sorted_class39_11 hl hu
  | 12, _ => sorted_class39_12 hl hu
  | 13, _ => sorted_class39_13 hl hu
  | 14, _ => sorted_class39_14 hl hu
  | 15, _ => sorted_class39_15 hl hu
  | 16, _ => sorted_class39_16 hl hu
  | 17, _ => sorted_class39_17 hl hu
  | 18, _ => sorted_class39_18 hl hu
  | 19, _ => sorted_class39_19 hl hu
  | 20, _ => sorted_class39_20 hl hu
  | 21, _ => sorted_class39_21 hl hu
  | 22, _ => sorted_class39_22 hl hu
  | 23, _ => sorted_class39_23 hl hu
  | i+24, h => False.elim (by omega)

theorem band39 {a n : ℕ} (ha : a < 39) (hc : a.Coprime 39) (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 39 a n-(n:ℝ)/(39:ℕ).totient|≤4*Real.sqrt n := by
  obtain ⟨fits,unique,_⟩ := residueMap39_valid ⟨a,ha⟩ hc
  let c : Fin 24 := ⟨residueMap39.lookup a,fits⟩
  have key : a=grid39.group.residue c.val := (unique c).mpr rfl
  rw [key]
  exact fullBandForIndex39 hl hu c.val c.isLt

end Goldbach.SmallCompositeAP.SortedRows
end

import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources125
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources31
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources46
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources49
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources68

section
namespace Goldbach.SmallCompositeAP.SortedRows

theorem beforeSeventh25P0S0 (r : GridRow grid25 7) (c : ℕ) (u : Bool) :
    sampledGridWord r c (bandLayout262144.firstBin 0 0) (wordDepth bandLayout262144 0 0) (bandLayout262144.length 0 0) u=0 :=
  sampledBefore r c (bandLayout262144.firstBin 0 0) (wordDepth bandLayout262144 0 0) (bandLayout262144.length 0 0) u (by decide) (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C0P0S1Certificate (u : Bool) : PLift (RequiredSign25 0 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=0) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C0P0S1 (u : Bool) : RequiredSign25 0 0 1 u := (directSign25C0P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C0P1S0Certificate (u : Bool) : PLift (RequiredSign25 0 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=0) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C0P1S0 (u : Bool) : RequiredSign25 0 1 0 u := (directSign25C0P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C0P1S1Certificate (u : Bool) : PLift (RequiredSign25 0 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=0) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C0P1S1 (u : Bool) : RequiredSign25 0 1 1 u := (directSign25C0P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C0P2S1Certificate (u : Bool) : PLift (RequiredSign25 0 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=0) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C0P2S1 (u : Bool) : RequiredSign25 0 2 1 u := (directSign25C0P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C0P2S2Certificate (u : Bool) : PLift (RequiredSign25 0 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=0) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C0P2S2 (u : Bool) : RequiredSign25 0 2 2 u := (directSign25C0P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C0P3S1Certificate (u : Bool) : PLift (RequiredSign25 0 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=0) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C0P3S1 (u : Bool) : RequiredSign25 0 3 1 u := (directSign25C0P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C0P3S2Certificate (u : Bool) : PLift (RequiredSign25 0 3 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=0) shape25 family25 (by decide))
      3 2 u (windowTarget25P3S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C0P3S2 (u : Bool) : RequiredSign25 0 3 2 u := (directSign25C0P3S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C10P1S2Certificate (u : Bool) : PLift (RequiredSign25 10 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=10) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C10P1S2 (u : Bool) : RequiredSign25 10 1 2 u := (directSign25C10P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C10P2S1Certificate (u : Bool) : PLift (RequiredSign25 10 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=10) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C10P2S1 (u : Bool) : RequiredSign25 10 2 1 u := (directSign25C10P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C10P3S0Certificate (u : Bool) : PLift (RequiredSign25 10 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=10) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C10P3S0 (u : Bool) : RequiredSign25 10 3 0 u := (directSign25C10P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C10P3S1Certificate (u : Bool) : PLift (RequiredSign25 10 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=10) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C10P3S1 (u : Bool) : RequiredSign25 10 3 1 u := (directSign25C10P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P0S0Certificate (u : Bool) : PLift (RequiredSign25 11 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P0S0 (u : Bool) : RequiredSign25 11 0 0 u := (directSign25C11P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P0S1Certificate (u : Bool) : PLift (RequiredSign25 11 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P0S1 (u : Bool) : RequiredSign25 11 0 1 u := (directSign25C11P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P0S2Certificate (u : Bool) : PLift (RequiredSign25 11 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P0S2 (u : Bool) : RequiredSign25 11 0 2 u := (directSign25C11P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P1S2Certificate (u : Bool) : PLift (RequiredSign25 11 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P1S2 (u : Bool) : RequiredSign25 11 1 2 u := (directSign25C11P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P2S0Certificate (u : Bool) : PLift (RequiredSign25 11 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P2S0 (u : Bool) : RequiredSign25 11 2 0 u := (directSign25C11P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P2S1Certificate (u : Bool) : PLift (RequiredSign25 11 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P2S1 (u : Bool) : RequiredSign25 11 2 1 u := (directSign25C11P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P2S2Certificate (u : Bool) : PLift (RequiredSign25 11 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P2S2 (u : Bool) : RequiredSign25 11 2 2 u := (directSign25C11P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P3S0Certificate (u : Bool) : PLift (RequiredSign25 11 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P3S0 (u : Bool) : RequiredSign25 11 3 0 u := (directSign25C11P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P3S1Certificate (u : Bool) : PLift (RequiredSign25 11 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P3S1 (u : Bool) : RequiredSign25 11 3 1 u := (directSign25C11P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C11P3S2Certificate (u : Bool) : PLift (RequiredSign25 11 3 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=11) shape25 family25 (by decide))
      3 2 u (windowTarget25P3S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C11P3S2 (u : Bool) : RequiredSign25 11 3 2 u := (directSign25C11P3S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C12P0S0Certificate (u : Bool) : PLift (RequiredSign25 12 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=12) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C12P0S0 (u : Bool) : RequiredSign25 12 0 0 u := (directSign25C12P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C12P0S2Certificate (u : Bool) : PLift (RequiredSign25 12 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=12) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C12P0S2 (u : Bool) : RequiredSign25 12 0 2 u := (directSign25C12P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C12P1S0Certificate (u : Bool) : PLift (RequiredSign25 12 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=12) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C12P1S0 (u : Bool) : RequiredSign25 12 1 0 u := (directSign25C12P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C12P1S1Certificate (u : Bool) : PLift (RequiredSign25 12 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=12) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C12P1S1 (u : Bool) : RequiredSign25 12 1 1 u := (directSign25C12P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C12P1S2Certificate (u : Bool) : PLift (RequiredSign25 12 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=12) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C12P1S2 (u : Bool) : RequiredSign25 12 1 2 u := (directSign25C12P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C12P2S1Certificate (u : Bool) : PLift (RequiredSign25 12 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=12) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C12P2S1 (u : Bool) : RequiredSign25 12 2 1 u := (directSign25C12P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C12P3S0Certificate (u : Bool) : PLift (RequiredSign25 12 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=12) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C12P3S0 (u : Bool) : RequiredSign25 12 3 0 u := (directSign25C12P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C12P3S1Certificate (u : Bool) : PLift (RequiredSign25 12 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=12) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C12P3S1 (u : Bool) : RequiredSign25 12 3 1 u := (directSign25C12P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C12P3S2Certificate (u : Bool) : PLift (RequiredSign25 12 3 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=12) shape25 family25 (by decide))
      3 2 u (windowTarget25P3S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C12P3S2 (u : Bool) : RequiredSign25 12 3 2 u := (directSign25C12P3S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C13P1S1Certificate (u : Bool) : PLift (RequiredSign25 13 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=13) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C13P1S1 (u : Bool) : RequiredSign25 13 1 1 u := (directSign25C13P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C13P1S2Certificate (u : Bool) : PLift (RequiredSign25 13 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=13) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C13P1S2 (u : Bool) : RequiredSign25 13 1 2 u := (directSign25C13P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C13P2S0Certificate (u : Bool) : PLift (RequiredSign25 13 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=13) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C13P2S0 (u : Bool) : RequiredSign25 13 2 0 u := (directSign25C13P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C14P0S0Certificate (u : Bool) : PLift (RequiredSign25 14 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=14) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C14P0S0 (u : Bool) : RequiredSign25 14 0 0 u := (directSign25C14P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C14P0S1Certificate (u : Bool) : PLift (RequiredSign25 14 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=14) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C14P0S1 (u : Bool) : RequiredSign25 14 0 1 u := (directSign25C14P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C14P0S2Certificate (u : Bool) : PLift (RequiredSign25 14 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=14) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C14P0S2 (u : Bool) : RequiredSign25 14 0 2 u := (directSign25C14P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C14P2S0Certificate (u : Bool) : PLift (RequiredSign25 14 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=14) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C14P2S0 (u : Bool) : RequiredSign25 14 2 0 u := (directSign25C14P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C14P2S1Certificate (u : Bool) : PLift (RequiredSign25 14 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=14) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C14P2S1 (u : Bool) : RequiredSign25 14 2 1 u := (directSign25C14P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C14P2S2Certificate (u : Bool) : PLift (RequiredSign25 14 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=14) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C14P2S2 (u : Bool) : RequiredSign25 14 2 2 u := (directSign25C14P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C14P3S1Certificate (u : Bool) : PLift (RequiredSign25 14 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=14) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C14P3S1 (u : Bool) : RequiredSign25 14 3 1 u := (directSign25C14P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C15P0S0Certificate (u : Bool) : PLift (RequiredSign25 15 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=15) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C15P0S0 (u : Bool) : RequiredSign25 15 0 0 u := (directSign25C15P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C15P0S1Certificate (u : Bool) : PLift (RequiredSign25 15 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=15) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C15P0S1 (u : Bool) : RequiredSign25 15 0 1 u := (directSign25C15P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C15P0S2Certificate (u : Bool) : PLift (RequiredSign25 15 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=15) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C15P0S2 (u : Bool) : RequiredSign25 15 0 2 u := (directSign25C15P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C15P1S0Certificate (u : Bool) : PLift (RequiredSign25 15 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=15) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C15P1S0 (u : Bool) : RequiredSign25 15 1 0 u := (directSign25C15P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C15P1S1Certificate (u : Bool) : PLift (RequiredSign25 15 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=15) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C15P1S1 (u : Bool) : RequiredSign25 15 1 1 u := (directSign25C15P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C15P1S2Certificate (u : Bool) : PLift (RequiredSign25 15 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=15) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C15P1S2 (u : Bool) : RequiredSign25 15 1 2 u := (directSign25C15P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C15P2S1Certificate (u : Bool) : PLift (RequiredSign25 15 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=15) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C15P2S1 (u : Bool) : RequiredSign25 15 2 1 u := (directSign25C15P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C15P2S2Certificate (u : Bool) : PLift (RequiredSign25 15 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=15) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C15P2S2 (u : Bool) : RequiredSign25 15 2 2 u := (directSign25C15P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C16P0S0Certificate (u : Bool) : PLift (RequiredSign25 16 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=16) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C16P0S0 (u : Bool) : RequiredSign25 16 0 0 u := (directSign25C16P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C16P0S2Certificate (u : Bool) : PLift (RequiredSign25 16 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=16) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C16P0S2 (u : Bool) : RequiredSign25 16 0 2 u := (directSign25C16P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C16P2S2Certificate (u : Bool) : PLift (RequiredSign25 16 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=16) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C16P2S2 (u : Bool) : RequiredSign25 16 2 2 u := (directSign25C16P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C16P3S0Certificate (u : Bool) : PLift (RequiredSign25 16 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=16) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C16P3S0 (u : Bool) : RequiredSign25 16 3 0 u := (directSign25C16P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C16P3S1Certificate (u : Bool) : PLift (RequiredSign25 16 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=16) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C16P3S1 (u : Bool) : RequiredSign25 16 3 1 u := (directSign25C16P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C16P3S2Certificate (u : Bool) : PLift (RequiredSign25 16 3 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=16) shape25 family25 (by decide))
      3 2 u (windowTarget25P3S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C16P3S2 (u : Bool) : RequiredSign25 16 3 2 u := (directSign25C16P3S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C17P0S0Certificate (u : Bool) : PLift (RequiredSign25 17 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=17) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C17P0S0 (u : Bool) : RequiredSign25 17 0 0 u := (directSign25C17P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C17P0S2Certificate (u : Bool) : PLift (RequiredSign25 17 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=17) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C17P0S2 (u : Bool) : RequiredSign25 17 0 2 u := (directSign25C17P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C17P1S0Certificate (u : Bool) : PLift (RequiredSign25 17 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=17) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C17P1S0 (u : Bool) : RequiredSign25 17 1 0 u := (directSign25C17P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C17P2S0Certificate (u : Bool) : PLift (RequiredSign25 17 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=17) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C17P2S0 (u : Bool) : RequiredSign25 17 2 0 u := (directSign25C17P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C17P2S1Certificate (u : Bool) : PLift (RequiredSign25 17 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=17) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C17P2S1 (u : Bool) : RequiredSign25 17 2 1 u := (directSign25C17P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P0S0Certificate (u : Bool) : PLift (RequiredSign25 18 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P0S0 (u : Bool) : RequiredSign25 18 0 0 u := (directSign25C18P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P0S2Certificate (u : Bool) : PLift (RequiredSign25 18 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P0S2 (u : Bool) : RequiredSign25 18 0 2 u := (directSign25C18P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P1S0Certificate (u : Bool) : PLift (RequiredSign25 18 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P1S0 (u : Bool) : RequiredSign25 18 1 0 u := (directSign25C18P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P1S1Certificate (u : Bool) : PLift (RequiredSign25 18 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P1S1 (u : Bool) : RequiredSign25 18 1 1 u := (directSign25C18P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P1S2Certificate (u : Bool) : PLift (RequiredSign25 18 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P1S2 (u : Bool) : RequiredSign25 18 1 2 u := (directSign25C18P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P2S0Certificate (u : Bool) : PLift (RequiredSign25 18 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P2S0 (u : Bool) : RequiredSign25 18 2 0 u := (directSign25C18P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P2S1Certificate (u : Bool) : PLift (RequiredSign25 18 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P2S1 (u : Bool) : RequiredSign25 18 2 1 u := (directSign25C18P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P2S2Certificate (u : Bool) : PLift (RequiredSign25 18 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P2S2 (u : Bool) : RequiredSign25 18 2 2 u := (directSign25C18P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P3S0Certificate (u : Bool) : PLift (RequiredSign25 18 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P3S0 (u : Bool) : RequiredSign25 18 3 0 u := (directSign25C18P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P3S1Certificate (u : Bool) : PLift (RequiredSign25 18 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P3S1 (u : Bool) : RequiredSign25 18 3 1 u := (directSign25C18P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C18P3S2Certificate (u : Bool) : PLift (RequiredSign25 18 3 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=18) shape25 family25 (by decide))
      3 2 u (windowTarget25P3S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C18P3S2 (u : Bool) : RequiredSign25 18 3 2 u := (directSign25C18P3S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C19P0S0Certificate (u : Bool) : PLift (RequiredSign25 19 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=19) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C19P0S0 (u : Bool) : RequiredSign25 19 0 0 u := (directSign25C19P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C19P0S1Certificate (u : Bool) : PLift (RequiredSign25 19 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=19) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C19P0S1 (u : Bool) : RequiredSign25 19 0 1 u := (directSign25C19P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C19P0S2Certificate (u : Bool) : PLift (RequiredSign25 19 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=19) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C19P0S2 (u : Bool) : RequiredSign25 19 0 2 u := (directSign25C19P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C19P1S0Certificate (u : Bool) : PLift (RequiredSign25 19 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=19) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C19P1S0 (u : Bool) : RequiredSign25 19 1 0 u := (directSign25C19P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C19P1S2Certificate (u : Bool) : PLift (RequiredSign25 19 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=19) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C19P1S2 (u : Bool) : RequiredSign25 19 1 2 u := (directSign25C19P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C19P2S0Certificate (u : Bool) : PLift (RequiredSign25 19 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=19) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C19P2S0 (u : Bool) : RequiredSign25 19 2 0 u := (directSign25C19P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C19P2S1Certificate (u : Bool) : PLift (RequiredSign25 19 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=19) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C19P2S1 (u : Bool) : RequiredSign25 19 2 1 u := (directSign25C19P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C19P2S2Certificate (u : Bool) : PLift (RequiredSign25 19 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=19) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C19P2S2 (u : Bool) : RequiredSign25 19 2 2 u := (directSign25C19P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C19P3S1Certificate (u : Bool) : PLift (RequiredSign25 19 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=19) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C19P3S1 (u : Bool) : RequiredSign25 19 3 1 u := (directSign25C19P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C1P0S0Certificate (u : Bool) : PLift (RequiredSign25 1 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=1) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C1P0S0 (u : Bool) : RequiredSign25 1 0 0 u := (directSign25C1P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C1P0S1Certificate (u : Bool) : PLift (RequiredSign25 1 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=1) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C1P0S1 (u : Bool) : RequiredSign25 1 0 1 u := (directSign25C1P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C1P1S0Certificate (u : Bool) : PLift (RequiredSign25 1 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=1) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C1P1S0 (u : Bool) : RequiredSign25 1 1 0 u := (directSign25C1P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C1P1S1Certificate (u : Bool) : PLift (RequiredSign25 1 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=1) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C1P1S1 (u : Bool) : RequiredSign25 1 1 1 u := (directSign25C1P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C1P1S2Certificate (u : Bool) : PLift (RequiredSign25 1 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=1) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C1P1S2 (u : Bool) : RequiredSign25 1 1 2 u := (directSign25C1P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C1P2S0Certificate (u : Bool) : PLift (RequiredSign25 1 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=1) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C1P2S0 (u : Bool) : RequiredSign25 1 2 0 u := (directSign25C1P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C1P2S1Certificate (u : Bool) : PLift (RequiredSign25 1 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=1) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C1P2S1 (u : Bool) : RequiredSign25 1 2 1 u := (directSign25C1P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C1P2S2Certificate (u : Bool) : PLift (RequiredSign25 1 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=1) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C1P2S2 (u : Bool) : RequiredSign25 1 2 2 u := (directSign25C1P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C1P3S0Certificate (u : Bool) : PLift (RequiredSign25 1 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=1) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C1P3S0 (u : Bool) : RequiredSign25 1 3 0 u := (directSign25C1P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C3P0S1Certificate (u : Bool) : PLift (RequiredSign25 3 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=3) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C3P0S1 (u : Bool) : RequiredSign25 3 0 1 u := (directSign25C3P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C3P0S2Certificate (u : Bool) : PLift (RequiredSign25 3 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=3) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C3P0S2 (u : Bool) : RequiredSign25 3 0 2 u := (directSign25C3P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C3P1S1Certificate (u : Bool) : PLift (RequiredSign25 3 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=3) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C3P1S1 (u : Bool) : RequiredSign25 3 1 1 u := (directSign25C3P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C3P2S0Certificate (u : Bool) : PLift (RequiredSign25 3 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=3) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C3P2S0 (u : Bool) : RequiredSign25 3 2 0 u := (directSign25C3P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C3P3S1Certificate (u : Bool) : PLift (RequiredSign25 3 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=3) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C3P3S1 (u : Bool) : RequiredSign25 3 3 1 u := (directSign25C3P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C4P1S0Certificate (u : Bool) : PLift (RequiredSign25 4 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=4) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C4P1S0 (u : Bool) : RequiredSign25 4 1 0 u := (directSign25C4P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C4P1S1Certificate (u : Bool) : PLift (RequiredSign25 4 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=4) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C4P1S1 (u : Bool) : RequiredSign25 4 1 1 u := (directSign25C4P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C4P1S2Certificate (u : Bool) : PLift (RequiredSign25 4 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=4) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C4P1S2 (u : Bool) : RequiredSign25 4 1 2 u := (directSign25C4P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C4P2S0Certificate (u : Bool) : PLift (RequiredSign25 4 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=4) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C4P2S0 (u : Bool) : RequiredSign25 4 2 0 u := (directSign25C4P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C4P2S1Certificate (u : Bool) : PLift (RequiredSign25 4 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=4) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C4P2S1 (u : Bool) : RequiredSign25 4 2 1 u := (directSign25C4P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C4P2S2Certificate (u : Bool) : PLift (RequiredSign25 4 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=4) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C4P2S2 (u : Bool) : RequiredSign25 4 2 2 u := (directSign25C4P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C4P3S0Certificate (u : Bool) : PLift (RequiredSign25 4 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=4) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C4P3S0 (u : Bool) : RequiredSign25 4 3 0 u := (directSign25C4P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C4P3S1Certificate (u : Bool) : PLift (RequiredSign25 4 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=4) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C4P3S1 (u : Bool) : RequiredSign25 4 3 1 u := (directSign25C4P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C5P0S0Certificate (u : Bool) : PLift (RequiredSign25 5 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=5) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C5P0S0 (u : Bool) : RequiredSign25 5 0 0 u := (directSign25C5P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C5P0S1Certificate (u : Bool) : PLift (RequiredSign25 5 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=5) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C5P0S1 (u : Bool) : RequiredSign25 5 0 1 u := (directSign25C5P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C5P0S2Certificate (u : Bool) : PLift (RequiredSign25 5 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=5) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C5P0S2 (u : Bool) : RequiredSign25 5 0 2 u := (directSign25C5P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C5P1S0Certificate (u : Bool) : PLift (RequiredSign25 5 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=5) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C5P1S0 (u : Bool) : RequiredSign25 5 1 0 u := (directSign25C5P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C5P2S1Certificate (u : Bool) : PLift (RequiredSign25 5 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=5) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C5P2S1 (u : Bool) : RequiredSign25 5 2 1 u := (directSign25C5P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C5P2S2Certificate (u : Bool) : PLift (RequiredSign25 5 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=5) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C5P2S2 (u : Bool) : RequiredSign25 5 2 2 u := (directSign25C5P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C5P3S0Certificate (u : Bool) : PLift (RequiredSign25 5 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=5) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C5P3S0 (u : Bool) : RequiredSign25 5 3 0 u := (directSign25C5P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C5P3S1Certificate (u : Bool) : PLift (RequiredSign25 5 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=5) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C5P3S1 (u : Bool) : RequiredSign25 5 3 1 u := (directSign25C5P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C5P3S2Certificate (u : Bool) : PLift (RequiredSign25 5 3 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=5) shape25 family25 (by decide))
      3 2 u (windowTarget25P3S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C5P3S2 (u : Bool) : RequiredSign25 5 3 2 u := (directSign25C5P3S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C6P0S0Certificate (u : Bool) : PLift (RequiredSign25 6 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=6) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C6P0S0 (u : Bool) : RequiredSign25 6 0 0 u := (directSign25C6P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C6P0S1Certificate (u : Bool) : PLift (RequiredSign25 6 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=6) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C6P0S1 (u : Bool) : RequiredSign25 6 0 1 u := (directSign25C6P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C6P1S0Certificate (u : Bool) : PLift (RequiredSign25 6 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=6) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C6P1S0 (u : Bool) : RequiredSign25 6 1 0 u := (directSign25C6P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C6P1S1Certificate (u : Bool) : PLift (RequiredSign25 6 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=6) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C6P1S1 (u : Bool) : RequiredSign25 6 1 1 u := (directSign25C6P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C6P1S2Certificate (u : Bool) : PLift (RequiredSign25 6 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=6) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C6P1S2 (u : Bool) : RequiredSign25 6 1 2 u := (directSign25C6P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C6P2S1Certificate (u : Bool) : PLift (RequiredSign25 6 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=6) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C6P2S1 (u : Bool) : RequiredSign25 6 2 1 u := (directSign25C6P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C6P3S0Certificate (u : Bool) : PLift (RequiredSign25 6 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=6) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C6P3S0 (u : Bool) : RequiredSign25 6 3 0 u := (directSign25C6P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C6P3S1Certificate (u : Bool) : PLift (RequiredSign25 6 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=6) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C6P3S1 (u : Bool) : RequiredSign25 6 3 1 u := (directSign25C6P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P0S0Certificate (u : Bool) : PLift (RequiredSign25 7 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P0S0 (u : Bool) : RequiredSign25 7 0 0 u := (directSign25C7P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P0S1Certificate (u : Bool) : PLift (RequiredSign25 7 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P0S1 (u : Bool) : RequiredSign25 7 0 1 u := (directSign25C7P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P1S0Certificate (u : Bool) : PLift (RequiredSign25 7 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P1S0 (u : Bool) : RequiredSign25 7 1 0 u := (directSign25C7P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P1S1Certificate (u : Bool) : PLift (RequiredSign25 7 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P1S1 (u : Bool) : RequiredSign25 7 1 1 u := (directSign25C7P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P1S2Certificate (u : Bool) : PLift (RequiredSign25 7 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P1S2 (u : Bool) : RequiredSign25 7 1 2 u := (directSign25C7P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P2S0Certificate (u : Bool) : PLift (RequiredSign25 7 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P2S0 (u : Bool) : RequiredSign25 7 2 0 u := (directSign25C7P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P2S1Certificate (u : Bool) : PLift (RequiredSign25 7 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P2S1 (u : Bool) : RequiredSign25 7 2 1 u := (directSign25C7P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P2S2Certificate (u : Bool) : PLift (RequiredSign25 7 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P2S2 (u : Bool) : RequiredSign25 7 2 2 u := (directSign25C7P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P3S0Certificate (u : Bool) : PLift (RequiredSign25 7 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P3S0 (u : Bool) : RequiredSign25 7 3 0 u := (directSign25C7P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C7P3S1Certificate (u : Bool) : PLift (RequiredSign25 7 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=7) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C7P3S1 (u : Bool) : RequiredSign25 7 3 1 u := (directSign25C7P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C8P0S0Certificate (u : Bool) : PLift (RequiredSign25 8 0 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=8) shape25 family25 (by decide))
      0 0 u (windowTarget25P0S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C8P0S0 (u : Bool) : RequiredSign25 8 0 0 u := (directSign25C8P0S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C8P0S1Certificate (u : Bool) : PLift (RequiredSign25 8 0 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=8) shape25 family25 (by decide))
      0 1 u (windowTarget25P0S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C8P0S1 (u : Bool) : RequiredSign25 8 0 1 u := (directSign25C8P0S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C8P0S2Certificate (u : Bool) : PLift (RequiredSign25 8 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=8) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C8P0S2 (u : Bool) : RequiredSign25 8 0 2 u := (directSign25C8P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C8P1S0Certificate (u : Bool) : PLift (RequiredSign25 8 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=8) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C8P1S0 (u : Bool) : RequiredSign25 8 1 0 u := (directSign25C8P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C8P1S1Certificate (u : Bool) : PLift (RequiredSign25 8 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=8) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C8P1S1 (u : Bool) : RequiredSign25 8 1 1 u := (directSign25C8P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C8P1S2Certificate (u : Bool) : PLift (RequiredSign25 8 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=8) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C8P1S2 (u : Bool) : RequiredSign25 8 1 2 u := (directSign25C8P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C8P2S0Certificate (u : Bool) : PLift (RequiredSign25 8 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=8) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C8P2S0 (u : Bool) : RequiredSign25 8 2 0 u := (directSign25C8P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C8P2S1Certificate (u : Bool) : PLift (RequiredSign25 8 2 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=8) shape25 family25 (by decide))
      2 1 u (windowTarget25P2S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C8P2S1 (u : Bool) : RequiredSign25 8 2 1 u := (directSign25C8P2S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C8P3S2Certificate (u : Bool) : PLift (RequiredSign25 8 3 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=8) shape25 family25 (by decide))
      3 2 u (windowTarget25P3S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C8P3S2 (u : Bool) : RequiredSign25 8 3 2 u := (directSign25C8P3S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C9P0S2Certificate (u : Bool) : PLift (RequiredSign25 9 0 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=9) shape25 family25 (by decide))
      0 2 u (windowTarget25P0S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C9P0S2 (u : Bool) : RequiredSign25 9 0 2 u := (directSign25C9P0S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C9P1S0Certificate (u : Bool) : PLift (RequiredSign25 9 1 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=9) shape25 family25 (by decide))
      1 0 u (windowTarget25P1S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C9P1S0 (u : Bool) : RequiredSign25 9 1 0 u := (directSign25C9P1S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C9P1S1Certificate (u : Bool) : PLift (RequiredSign25 9 1 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=9) shape25 family25 (by decide))
      1 1 u (windowTarget25P1S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C9P1S1 (u : Bool) : RequiredSign25 9 1 1 u := (directSign25C9P1S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C9P1S2Certificate (u : Bool) : PLift (RequiredSign25 9 1 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=9) shape25 family25 (by decide))
      1 2 u (windowTarget25P1S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C9P1S2 (u : Bool) : RequiredSign25 9 1 2 u := (directSign25C9P1S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C9P2S0Certificate (u : Bool) : PLift (RequiredSign25 9 2 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=9) shape25 family25 (by decide))
      2 0 u (windowTarget25P2S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C9P2S0 (u : Bool) : RequiredSign25 9 2 0 u := (directSign25C9P2S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C9P2S2Certificate (u : Bool) : PLift (RequiredSign25 9 2 2 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=9) shape25 family25 (by decide))
      2 2 u (windowTarget25P2S2 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C9P2S2 (u : Bool) : RequiredSign25 9 2 2 u := (directSign25C9P2S2Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C9P3S0Certificate (u : Bool) : PLift (RequiredSign25 9 3 0 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=9) shape25 family25 (by decide))
      3 0 u (windowTarget25P3S0 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C9P3S0 (u : Bool) : RequiredSign25 9 3 0 u := (directSign25C9P3S0Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def directSign25C9P3S1Certificate (u : Bool) : PLift (RequiredSign25 9 3 1 u) :=
  ⟨by
    exact windowWord (l:=bandLayout262144) (g:=grid25) (buildLayoutBatch (c:=9) shape25 family25 (by decide))
      3 1 u (windowTarget25P3S1 u) (by cases u <;> decide +kernel)⟩

theorem directSign25C9P3S1 (u : Bool) : RequiredSign25 9 3 1 u := (directSign25C9P3S1Certificate u).down

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S0K6False : {v : ℕ // v=sampledGridWord row25_6 0 (bandLayout262144.firstBin 0 0) (wordDepth bandLayout262144 0 0) (bandLayout262144.length 0 0) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S0K6True : {v : ℕ // v=sampledGridWord row25_6 0 (bandLayout262144.firstBin 0 0) (wordDepth bandLayout262144 0 0) (bandLayout262144.length 0 0) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S2K4False : {v : ℕ // v=sampledGridWord row25_4 0 (bandLayout262144.firstBin 0 2) (wordDepth bandLayout262144 0 2) (bandLayout262144.length 0 2) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S2K4True : {v : ℕ // v=sampledGridWord row25_4 0 (bandLayout262144.firstBin 0 2) (wordDepth bandLayout262144 0 2) (bandLayout262144.length 0 2) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S2K5False : {v : ℕ // v=sampledGridWord row25_5 0 (bandLayout262144.firstBin 0 2) (wordDepth bandLayout262144 0 2) (bandLayout262144.length 0 2) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S2K5True : {v : ℕ // v=sampledGridWord row25_5 0 (bandLayout262144.firstBin 0 2) (wordDepth bandLayout262144 0 2) (bandLayout262144.length 0 2) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S2K6False : {v : ℕ // v=sampledGridWord row25_6 0 (bandLayout262144.firstBin 0 2) (wordDepth bandLayout262144 0 2) (bandLayout262144.length 0 2) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S2K6True : {v : ℕ // v=sampledGridWord row25_6 0 (bandLayout262144.firstBin 0 2) (wordDepth bandLayout262144 0 2) (bandLayout262144.length 0 2) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S2K7False : {v : ℕ // v=sampledGridWord row25_7 0 (bandLayout262144.firstBin 0 2) (wordDepth bandLayout262144 0 2) (bandLayout262144.length 0 2) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P0S2K7True : {v : ℕ // v=sampledGridWord row25_7 0 (bandLayout262144.firstBin 0 2) (wordDepth bandLayout262144 0 2) (bandLayout262144.length 0 2) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K2False : {v : ℕ // v=sampledGridWord row25_2 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K2True : {v : ℕ // v=sampledGridWord row25_2 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K3False : {v : ℕ // v=sampledGridWord row25_3 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K3True : {v : ℕ // v=sampledGridWord row25_3 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K4False : {v : ℕ // v=sampledGridWord row25_4 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K4True : {v : ℕ // v=sampledGridWord row25_4 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K6False : {v : ℕ // v=sampledGridWord row25_6 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K6True : {v : ℕ // v=sampledGridWord row25_6 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K7False : {v : ℕ // v=sampledGridWord row25_7 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) false} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def moment25C0P1S2K7True : {v : ℕ // v=sampledGridWord row25_7 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) true} := by
  refine ⟨?number,?agrees⟩
  case agrees => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def storedSide25C1P0S2FalseFalse : {v : ℕ // v=sideWord ((buildLayoutBatch (c:=1) shape25 family25 (by decide)) 0 2).data false false} := by
  refine ⟨?value,?agreement⟩
  case agreement => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def storedSide25C1P0S2FalseTrue : {v : ℕ // v=sideWord ((buildLayoutBatch (c:=1) shape25 family25 (by decide)) 0 2).data false true} := by
  refine ⟨?value,?agreement⟩
  case agreement => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def storedSide25C1P0S2TrueFalse : {v : ℕ // v=sideWord ((buildLayoutBatch (c:=1) shape25 family25 (by decide)) 0 2).data true false} := by
  refine ⟨?value,?agreement⟩
  case agreement => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def storedSide25C1P0S2TrueTrue : {v : ℕ // v=sideWord ((buildLayoutBatch (c:=1) shape25 family25 (by decide)) 0 2).data true true} := by
  refine ⟨?value,?agreement⟩
  case agreement => conv => rhs; whnf


end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass25N13Details
end SourceSortedClass25N13Details
open SourceSortedClass25N13Details

private noncomputable def SourceSortedClass25N13Details.batches : LayoutBatches grid25 bandLayout262144 13 :=
  buildLayoutBatch shape25 family25 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem SourceSortedClass25N13Details.signs : ∀ p s u, FastGridCheck batches 20 364 slope25 (fun k => allowance25 k+1) offset25 p s u := by
  intro p s u
  fin_cases p <;> fin_cases s
  · exact directSign25C13P0S0 u
  · exact directSign25C13P0S1 u
  · exact directSign25C13P0S2 u
  · exact directSign25C13P1S0 u
  · exact directSign25C13P1S1 u
  · exact directSign25C13P1S2 u
  · exact directSign25C13P2S0 u
  · exact directSign25C13P2S1 u
  · exact directSign25C13P2S2 u
  · exact directSign25C13P3S0 u
  · exact directSign25C13P3S1 u
  · exact directSign25C13P3S2 u

theorem sorted_class25_13 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 25 (grid25.group.residue 13) n-(n:ℝ)/(25:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks25 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape25 scanRoom25 batches (by decide) 20 364 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def windowMoments25C0P0S0 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => moment25C0P0S0K1False.val
  | ⟨0,_⟩,true => moment25C0P0S0K1True.val
  | ⟨1,_⟩,false => moment25C0P0S0K2False.val
  | ⟨1,_⟩,true => moment25C0P0S0K2True.val
  | ⟨2,_⟩,false => moment25C0P0S0K3False.val
  | ⟨2,_⟩,true => moment25C0P0S0K3True.val
  | ⟨3,_⟩,false => moment25C0P0S0K4False.val
  | ⟨3,_⟩,true => moment25C0P0S0K4True.val
  | ⟨4,_⟩,false => moment25C0P0S0K5False.val
  | ⟨4,_⟩,true => moment25C0P0S0K5True.val
  | ⟨5,_⟩,false => moment25C0P0S0K6False.val
  | ⟨5,_⟩,true => moment25C0P0S0K6True.val
  | ⟨6,_⟩,_ => 0
  | ⟨m+7,h⟩,_ => False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numericSign25C0P0S0 (u : Bool) : signedWordCheck u 104 (bandLayout262144.length 0 0+1)
    (windowTarget25P0S0 u).val (sideWord windowMoments25C0P0S0 u false) (sideWord windowMoments25C0P0S0 u true)=true := by
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def windowMoments25C0P0S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => moment25C0P0S2K1False.val
  | ⟨0,_⟩,true => moment25C0P0S2K1True.val
  | ⟨1,_⟩,false => moment25C0P0S2K2False.val
  | ⟨1,_⟩,true => moment25C0P0S2K2True.val
  | ⟨2,_⟩,false => moment25C0P0S2K3False.val
  | ⟨2,_⟩,true => moment25C0P0S2K3True.val
  | ⟨3,_⟩,false => moment25C0P0S2K4False.val
  | ⟨3,_⟩,true => moment25C0P0S2K4True.val
  | ⟨4,_⟩,false => moment25C0P0S2K5False.val
  | ⟨4,_⟩,true => moment25C0P0S2K5True.val
  | ⟨5,_⟩,false => moment25C0P0S2K6False.val
  | ⟨5,_⟩,true => moment25C0P0S2K6True.val
  | ⟨6,_⟩,false => moment25C0P0S2K7False.val
  | ⟨6,_⟩,true => moment25C0P0S2K7True.val
  | ⟨m+7,h⟩,_ => False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numericSign25C0P0S2 (u : Bool) : signedWordCheck u 104 (bandLayout262144.length 0 2+1)
    (windowTarget25P0S2 u).val (sideWord windowMoments25C0P0S2 u false) (sideWord windowMoments25C0P0S2 u true)=true := by
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def windowMoments25C0P1S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => moment25C0P1S2K1False.val
  | ⟨0,_⟩,true => moment25C0P1S2K1True.val
  | ⟨1,_⟩,false => moment25C0P1S2K2False.val
  | ⟨1,_⟩,true => moment25C0P1S2K2True.val
  | ⟨2,_⟩,false => moment25C0P1S2K3False.val
  | ⟨2,_⟩,true => moment25C0P1S2K3True.val
  | ⟨3,_⟩,false => moment25C0P1S2K4False.val
  | ⟨3,_⟩,true => moment25C0P1S2K4True.val
  | ⟨4,_⟩,false => moment25C0P1S2K5False.val
  | ⟨4,_⟩,true => moment25C0P1S2K5True.val
  | ⟨5,_⟩,false => moment25C0P1S2K6False.val
  | ⟨5,_⟩,true => moment25C0P1S2K6True.val
  | ⟨6,_⟩,false => moment25C0P1S2K7False.val
  | ⟨6,_⟩,true => moment25C0P1S2K7True.val
  | ⟨m+7,h⟩,_ => False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numericSign25C0P1S2 (u : Bool) : signedWordCheck u 104 (bandLayout262144.length 1 2+1)
    (windowTarget25P1S2 u).val (sideWord windowMoments25C0P1S2 u false) (sideWord windowMoments25C0P1S2 u true)=true := by
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sideCheck25C1P0S2 (u : Bool) : RequiredSign25 1 0 2 u := by
  cases u with
  | false =>
    exact windowSidePair (g:=grid25) (l:=bandLayout262144) (buildLayoutBatch (c:=1) shape25 family25 (by decide)) 0 2 false
      (windowTarget25P0S2 false) storedSide25C1P0S2FalseFalse storedSide25C1P0S2FalseTrue (by decide +kernel)
  | true =>
    exact windowSidePair (g:=grid25) (l:=bandLayout262144) (buildLayoutBatch (c:=1) shape25 family25 (by decide)) 0 2 true
      (windowTarget25P0S2 true) storedSide25C1P0S2TrueFalse storedSide25C1P0S2TrueTrue (by decide +kernel)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourceCertifiedSign25C0P0S0Details
end SourceCertifiedSign25C0P0S0Details
open SourceCertifiedSign25C0P0S0Details

private theorem SourceCertifiedSign25C0P0S0Details.valuesAgree (m : Fin 7) (side : Bool) : windowMoments25C0P0S0 m side=
    sampledGridWord (family25.rows m) 0 (bandLayout262144.firstBin 0 0) (wordDepth bandLayout262144 0 0) (bandLayout262144.length 0 0) side := by
  match m,side with
  | ⟨0,_⟩,false => exact moment25C0P0S0K1False.property
  | ⟨0,_⟩,true => exact moment25C0P0S0K1True.property
  | ⟨1,_⟩,false => exact moment25C0P0S0K2False.property
  | ⟨1,_⟩,true => exact moment25C0P0S0K2True.property
  | ⟨2,_⟩,false => exact moment25C0P0S0K3False.property
  | ⟨2,_⟩,true => exact moment25C0P0S0K3True.property
  | ⟨3,_⟩,false => exact moment25C0P0S0K4False.property
  | ⟨3,_⟩,true => exact moment25C0P0S0K4True.property
  | ⟨4,_⟩,false => exact moment25C0P0S0K5False.property
  | ⟨4,_⟩,true => exact moment25C0P0S0K5True.property
  | ⟨5,_⟩,false => exact moment25C0P0S0K6False.property
  | ⟨5,_⟩,true => exact moment25C0P0S0K6True.property
  | ⟨6,_⟩,false => exact (beforeSeventh25P0S0 row25_7 0 false).symm
  | ⟨6,_⟩,true => exact (beforeSeventh25P0S0 row25_7 0 true).symm
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

theorem certifiedSign25C0P0S0 (u : Bool) : FastGridCheck (buildLayoutBatch (c:=0) shape25 family25 (by decide)) 20 364 slope25 (fun k => allowance25 k+1) offset25 0 0 u :=
  signsOfGridFamily shape25 family25 (c:=0) (by decide) 0 0 u (windowTarget25P0S0 u) windowMoments25C0P0S0 valuesAgree (numericSign25C0P0S0 u)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourceCertifiedSign25C0P0S2Details
end SourceCertifiedSign25C0P0S2Details
open SourceCertifiedSign25C0P0S2Details

private theorem SourceCertifiedSign25C0P0S2Details.valuesAgree (m : Fin 7) (side : Bool) : windowMoments25C0P0S2 m side=
    sampledGridWord (family25.rows m) 0 (bandLayout262144.firstBin 0 2) (wordDepth bandLayout262144 0 2) (bandLayout262144.length 0 2) side := by
  match m,side with
  | ⟨0,_⟩,false => exact moment25C0P0S2K1False.property
  | ⟨0,_⟩,true => exact moment25C0P0S2K1True.property
  | ⟨1,_⟩,false => exact moment25C0P0S2K2False.property
  | ⟨1,_⟩,true => exact moment25C0P0S2K2True.property
  | ⟨2,_⟩,false => exact moment25C0P0S2K3False.property
  | ⟨2,_⟩,true => exact moment25C0P0S2K3True.property
  | ⟨3,_⟩,false => exact moment25C0P0S2K4False.property
  | ⟨3,_⟩,true => exact moment25C0P0S2K4True.property
  | ⟨4,_⟩,false => exact moment25C0P0S2K5False.property
  | ⟨4,_⟩,true => exact moment25C0P0S2K5True.property
  | ⟨5,_⟩,false => exact moment25C0P0S2K6False.property
  | ⟨5,_⟩,true => exact moment25C0P0S2K6True.property
  | ⟨6,_⟩,false => exact moment25C0P0S2K7False.property
  | ⟨6,_⟩,true => exact moment25C0P0S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

theorem certifiedSign25C0P0S2 (u : Bool) : FastGridCheck (buildLayoutBatch (c:=0) shape25 family25 (by decide)) 20 364 slope25 (fun k => allowance25 k+1) offset25 0 2 u :=
  signsOfGridFamily shape25 family25 (c:=0) (by decide) 0 2 u (windowTarget25P0S2 u) windowMoments25C0P0S2 valuesAgree (numericSign25C0P0S2 u)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourceCertifiedSign25C0P1S2Details
end SourceCertifiedSign25C0P1S2Details
open SourceCertifiedSign25C0P1S2Details

private theorem SourceCertifiedSign25C0P1S2Details.valuesAgree (m : Fin 7) (side : Bool) : windowMoments25C0P1S2 m side=
    sampledGridWord (family25.rows m) 0 (bandLayout262144.firstBin 1 2) (wordDepth bandLayout262144 1 2) (bandLayout262144.length 1 2) side := by
  match m,side with
  | ⟨0,_⟩,false => exact moment25C0P1S2K1False.property
  | ⟨0,_⟩,true => exact moment25C0P1S2K1True.property
  | ⟨1,_⟩,false => exact moment25C0P1S2K2False.property
  | ⟨1,_⟩,true => exact moment25C0P1S2K2True.property
  | ⟨2,_⟩,false => exact moment25C0P1S2K3False.property
  | ⟨2,_⟩,true => exact moment25C0P1S2K3True.property
  | ⟨3,_⟩,false => exact moment25C0P1S2K4False.property
  | ⟨3,_⟩,true => exact moment25C0P1S2K4True.property
  | ⟨4,_⟩,false => exact moment25C0P1S2K5False.property
  | ⟨4,_⟩,true => exact moment25C0P1S2K5True.property
  | ⟨5,_⟩,false => exact moment25C0P1S2K6False.property
  | ⟨5,_⟩,true => exact moment25C0P1S2K6True.property
  | ⟨6,_⟩,false => exact moment25C0P1S2K7False.property
  | ⟨6,_⟩,true => exact moment25C0P1S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

theorem certifiedSign25C0P1S2 (u : Bool) : FastGridCheck (buildLayoutBatch (c:=0) shape25 family25 (by decide)) 20 364 slope25 (fun k => allowance25 k+1) offset25 1 2 u :=
  signsOfGridFamily shape25 family25 (c:=0) (by decide) 1 2 u (windowTarget25P1S2 u) windowMoments25C0P1S2 valuesAgree (numericSign25C0P1S2 u)

end Goldbach.SmallCompositeAP.SortedRows
end

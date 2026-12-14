import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources3
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources45
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources59
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources84

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis0Certificate : PLift (∀ i j : Fin 24, expression 0 i.val j.val = coefficient 0 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis0 : ∀ i j : Fin 24, expression 0 i.val j.val = coefficient 0 i.val j.val := basis0Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis13Certificate : PLift (∀ i j : Fin 24, expression 13 i.val j.val = coefficient 13 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis13 : ∀ i j : Fin 24, expression 13 i.val j.val = coefficient 13 i.val j.val := basis13Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis14Certificate : PLift (∀ i j : Fin 24, expression 14 i.val j.val = coefficient 14 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis14 : ∀ i j : Fin 24, expression 14 i.val j.val = coefficient 14 i.val j.val := basis14Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis15Certificate : PLift (∀ i j : Fin 24, expression 15 i.val j.val = coefficient 15 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis15 : ∀ i j : Fin 24, expression 15 i.val j.val = coefficient 15 i.val j.val := basis15Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis17Certificate : PLift (∀ i j : Fin 24, expression 17 i.val j.val = coefficient 17 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis17 : ∀ i j : Fin 24, expression 17 i.val j.val = coefficient 17 i.val j.val := basis17Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis3Certificate : PLift (∀ i j : Fin 24, expression 3 i.val j.val = coefficient 3 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis3 : ∀ i j : Fin 24, expression 3 i.val j.val = coefficient 3 i.val j.val := basis3Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis5Certificate : PLift (∀ i j : Fin 24, expression 5 i.val j.val = coefficient 5 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis5 : ∀ i j : Fin 24, expression 5 i.val j.val = coefficient 5 i.val j.val := basis5Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceRankWalk45Details
end SourceRankWalk45Details
open SourceRankWalk45Details

set_option maxRecDepth 50000 in
private noncomputable def SourceRankWalk45Details.shift45Certificate : PLift (∀ a : Fin 45, 45*(discrepancyOffset45 a.val+1) ≡ a.val [MOD discrepancyPrimes45.prod]) :=
  ⟨by decide +kernel⟩

private theorem SourceRankWalk45Details.shift45 : ∀ a : Fin 45, 45*(discrepancyOffset45 a.val+1) ≡ a.val [MOD discrepancyPrimes45.prod] := SourceRankWalk45Details.shift45Certificate.down

noncomputable def walkCheck45 (start size : ℕ) :=
  checkPages (fun a => if a.Coprime 45 then
    rankRecipe.walk (discrepancyOffset45 a) 35831808000 131710070791 52 discrepancyPrimes45 size start (wheelStage45.count a (45*(262144*start))) else true) 0 45

theorem rangeOfWalk45 {start size : ℕ} (ok : walkCheck45 start size=true) : DiscrepancyRange45 start size := by
  intro a ha i
  have checks := checkPages_sound ok a
  simp only [Nat.zero_add,ite_eq_left ha] at checks
  exact rankRecipe.walk_sound wheelStage45.correct (by decide) a.isLt ha (by decide) (shift45 a) (by decide) size start checks i

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C10Details
end SourcePackedColumn45C10Details
open SourcePackedColumn45C10Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part0 := savedNatural (columnSegment45T0D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part1 := savedNatural (columnSegment45T512D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part2 := savedNatural (columnSegment45T1024D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part3 := savedNatural (columnSegment45T1536D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part4 := savedNatural (columnSegment45T2048D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part5 := savedNatural (columnSegment45T2560D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part6 := savedNatural (columnSegment45T3072D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part7 := savedNatural (columnSegment45T3584D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part8 := savedNatural (columnSegment45T4096D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part9 := savedNatural (columnSegment45T4608D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part10 := savedNatural (columnSegment45T5120D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part11 := savedNatural (columnSegment45T5632D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part12 := savedNatural (columnSegment45T6144D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part13 := savedNatural (columnSegment45T6656D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part14 := savedNatural (columnSegment45T7168D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part15 := savedNatural (columnSegment45T7680D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part16 := savedNatural (columnSegment45T8192D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part17 := savedNatural (columnSegment45T8704D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part18 := savedNatural (columnSegment45T9216D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part19 := savedNatural (columnSegment45T9728D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part20 := savedNatural (columnSegment45T10240D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part21 := savedNatural (columnSegment45T10752D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part22 := savedNatural (columnSegment45T11264D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part23 := savedNatural (columnSegment45T11776D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part24 := savedNatural (columnSegment45T12288D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part25 := savedNatural (columnSegment45T12800D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part26 := savedNatural (columnSegment45T13312D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part27 := savedNatural (columnSegment45T13824D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part28 := savedNatural (columnSegment45T14336D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part29 := savedNatural (columnSegment45T14848D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part30 := savedNatural (columnSegment45T15360D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part31 := savedNatural (columnSegment45T15872D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part32 := savedNatural (columnSegment45T16384D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.part33 := savedNatural (columnSegment45T16896D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.assembled : AtomColumn grid45 15 0 19 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C10Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A19 : AtomColumn grid45 15 0 19 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C11Details
end SourcePackedColumn45C11Details
open SourcePackedColumn45C11Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part0 := savedNatural (columnSegment45T0D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part1 := savedNatural (columnSegment45T512D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part2 := savedNatural (columnSegment45T1024D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part3 := savedNatural (columnSegment45T1536D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part4 := savedNatural (columnSegment45T2048D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part5 := savedNatural (columnSegment45T2560D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part6 := savedNatural (columnSegment45T3072D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part7 := savedNatural (columnSegment45T3584D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part8 := savedNatural (columnSegment45T4096D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part9 := savedNatural (columnSegment45T4608D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part10 := savedNatural (columnSegment45T5120D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part11 := savedNatural (columnSegment45T5632D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part12 := savedNatural (columnSegment45T6144D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part13 := savedNatural (columnSegment45T6656D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part14 := savedNatural (columnSegment45T7168D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part15 := savedNatural (columnSegment45T7680D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part16 := savedNatural (columnSegment45T8192D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part17 := savedNatural (columnSegment45T8704D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part18 := savedNatural (columnSegment45T9216D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part19 := savedNatural (columnSegment45T9728D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part20 := savedNatural (columnSegment45T10240D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part21 := savedNatural (columnSegment45T10752D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part22 := savedNatural (columnSegment45T11264D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part23 := savedNatural (columnSegment45T11776D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part24 := savedNatural (columnSegment45T12288D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part25 := savedNatural (columnSegment45T12800D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part26 := savedNatural (columnSegment45T13312D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part27 := savedNatural (columnSegment45T13824D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part28 := savedNatural (columnSegment45T14336D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part29 := savedNatural (columnSegment45T14848D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part30 := savedNatural (columnSegment45T15360D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part31 := savedNatural (columnSegment45T15872D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part32 := savedNatural (columnSegment45T16384D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.part33 := savedNatural (columnSegment45T16896D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.assembled : AtomColumn grid45 15 0 22 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C11Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A22 : AtomColumn grid45 15 0 22 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C12Details
end SourcePackedColumn45C12Details
open SourcePackedColumn45C12Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part0 := savedNatural (columnSegment45T0D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part1 := savedNatural (columnSegment45T512D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part2 := savedNatural (columnSegment45T1024D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part3 := savedNatural (columnSegment45T1536D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part4 := savedNatural (columnSegment45T2048D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part5 := savedNatural (columnSegment45T2560D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part6 := savedNatural (columnSegment45T3072D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part7 := savedNatural (columnSegment45T3584D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part8 := savedNatural (columnSegment45T4096D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part9 := savedNatural (columnSegment45T4608D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part10 := savedNatural (columnSegment45T5120D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part11 := savedNatural (columnSegment45T5632D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part12 := savedNatural (columnSegment45T6144D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part13 := savedNatural (columnSegment45T6656D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part14 := savedNatural (columnSegment45T7168D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part15 := savedNatural (columnSegment45T7680D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part16 := savedNatural (columnSegment45T8192D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part17 := savedNatural (columnSegment45T8704D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part18 := savedNatural (columnSegment45T9216D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part19 := savedNatural (columnSegment45T9728D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part20 := savedNatural (columnSegment45T10240D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part21 := savedNatural (columnSegment45T10752D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part22 := savedNatural (columnSegment45T11264D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part23 := savedNatural (columnSegment45T11776D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part24 := savedNatural (columnSegment45T12288D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part25 := savedNatural (columnSegment45T12800D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part26 := savedNatural (columnSegment45T13312D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part27 := savedNatural (columnSegment45T13824D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part28 := savedNatural (columnSegment45T14336D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part29 := savedNatural (columnSegment45T14848D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part30 := savedNatural (columnSegment45T15360D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part31 := savedNatural (columnSegment45T15872D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part32 := savedNatural (columnSegment45T16384D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.part33 := savedNatural (columnSegment45T16896D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.assembled : AtomColumn grid45 15 0 23 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C12Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A23 : AtomColumn grid45 15 0 23 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C13Details
end SourcePackedColumn45C13Details
open SourcePackedColumn45C13Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part0 := savedNatural (columnSegment45T0D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part1 := savedNatural (columnSegment45T512D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part2 := savedNatural (columnSegment45T1024D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part3 := savedNatural (columnSegment45T1536D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part4 := savedNatural (columnSegment45T2048D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part5 := savedNatural (columnSegment45T2560D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part6 := savedNatural (columnSegment45T3072D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part7 := savedNatural (columnSegment45T3584D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part8 := savedNatural (columnSegment45T4096D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part9 := savedNatural (columnSegment45T4608D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part10 := savedNatural (columnSegment45T5120D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part11 := savedNatural (columnSegment45T5632D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part12 := savedNatural (columnSegment45T6144D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part13 := savedNatural (columnSegment45T6656D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part14 := savedNatural (columnSegment45T7168D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part15 := savedNatural (columnSegment45T7680D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part16 := savedNatural (columnSegment45T8192D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part17 := savedNatural (columnSegment45T8704D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part18 := savedNatural (columnSegment45T9216D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part19 := savedNatural (columnSegment45T9728D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part20 := savedNatural (columnSegment45T10240D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part21 := savedNatural (columnSegment45T10752D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part22 := savedNatural (columnSegment45T11264D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part23 := savedNatural (columnSegment45T11776D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part24 := savedNatural (columnSegment45T12288D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part25 := savedNatural (columnSegment45T12800D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part26 := savedNatural (columnSegment45T13312D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part27 := savedNatural (columnSegment45T13824D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part28 := savedNatural (columnSegment45T14336D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part29 := savedNatural (columnSegment45T14848D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part30 := savedNatural (columnSegment45T15360D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part31 := savedNatural (columnSegment45T15872D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part32 := savedNatural (columnSegment45T16384D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.part33 := savedNatural (columnSegment45T16896D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.assembled : AtomColumn grid45 15 0 26 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C13Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A26 : AtomColumn grid45 15 0 26 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C2Details
end SourcePackedColumn45C2Details
open SourcePackedColumn45C2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part0 := savedNatural (columnSegment45T0D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part1 := savedNatural (columnSegment45T512D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part2 := savedNatural (columnSegment45T1024D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part3 := savedNatural (columnSegment45T1536D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part4 := savedNatural (columnSegment45T2048D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part5 := savedNatural (columnSegment45T2560D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part6 := savedNatural (columnSegment45T3072D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part7 := savedNatural (columnSegment45T3584D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part8 := savedNatural (columnSegment45T4096D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part9 := savedNatural (columnSegment45T4608D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part10 := savedNatural (columnSegment45T5120D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part11 := savedNatural (columnSegment45T5632D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part12 := savedNatural (columnSegment45T6144D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part13 := savedNatural (columnSegment45T6656D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part14 := savedNatural (columnSegment45T7168D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part15 := savedNatural (columnSegment45T7680D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part16 := savedNatural (columnSegment45T8192D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part17 := savedNatural (columnSegment45T8704D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part18 := savedNatural (columnSegment45T9216D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part19 := savedNatural (columnSegment45T9728D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part20 := savedNatural (columnSegment45T10240D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part21 := savedNatural (columnSegment45T10752D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part22 := savedNatural (columnSegment45T11264D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part23 := savedNatural (columnSegment45T11776D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part24 := savedNatural (columnSegment45T12288D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part25 := savedNatural (columnSegment45T12800D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part26 := savedNatural (columnSegment45T13312D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part27 := savedNatural (columnSegment45T13824D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part28 := savedNatural (columnSegment45T14336D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part29 := savedNatural (columnSegment45T14848D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part30 := savedNatural (columnSegment45T15360D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part31 := savedNatural (columnSegment45T15872D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part32 := savedNatural (columnSegment45T16384D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.part33 := savedNatural (columnSegment45T16896D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.assembled : AtomColumn grid45 15 0 4 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C2Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A4 : AtomColumn grid45 15 0 4 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C21Details
end SourcePackedColumn45C21Details
open SourcePackedColumn45C21Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part0 := savedNatural (columnSegment45T0D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part1 := savedNatural (columnSegment45T512D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part2 := savedNatural (columnSegment45T1024D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part3 := savedNatural (columnSegment45T1536D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part4 := savedNatural (columnSegment45T2048D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part5 := savedNatural (columnSegment45T2560D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part6 := savedNatural (columnSegment45T3072D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part7 := savedNatural (columnSegment45T3584D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part8 := savedNatural (columnSegment45T4096D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part9 := savedNatural (columnSegment45T4608D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part10 := savedNatural (columnSegment45T5120D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part11 := savedNatural (columnSegment45T5632D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part12 := savedNatural (columnSegment45T6144D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part13 := savedNatural (columnSegment45T6656D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part14 := savedNatural (columnSegment45T7168D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part15 := savedNatural (columnSegment45T7680D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part16 := savedNatural (columnSegment45T8192D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part17 := savedNatural (columnSegment45T8704D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part18 := savedNatural (columnSegment45T9216D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part19 := savedNatural (columnSegment45T9728D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part20 := savedNatural (columnSegment45T10240D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part21 := savedNatural (columnSegment45T10752D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part22 := savedNatural (columnSegment45T11264D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part23 := savedNatural (columnSegment45T11776D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part24 := savedNatural (columnSegment45T12288D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part25 := savedNatural (columnSegment45T12800D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part26 := savedNatural (columnSegment45T13312D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part27 := savedNatural (columnSegment45T13824D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part28 := savedNatural (columnSegment45T14336D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part29 := savedNatural (columnSegment45T14848D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part30 := savedNatural (columnSegment45T15360D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part31 := savedNatural (columnSegment45T15872D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part32 := savedNatural (columnSegment45T16384D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.part33 := savedNatural (columnSegment45T16896D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.assembled : AtomColumn grid45 15 0 41 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C21Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A41 : AtomColumn grid45 15 0 41 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C22Details
end SourcePackedColumn45C22Details
open SourcePackedColumn45C22Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part0 := savedNatural (columnSegment45T0D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part1 := savedNatural (columnSegment45T512D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part2 := savedNatural (columnSegment45T1024D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part3 := savedNatural (columnSegment45T1536D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part4 := savedNatural (columnSegment45T2048D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part5 := savedNatural (columnSegment45T2560D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part6 := savedNatural (columnSegment45T3072D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part7 := savedNatural (columnSegment45T3584D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part8 := savedNatural (columnSegment45T4096D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part9 := savedNatural (columnSegment45T4608D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part10 := savedNatural (columnSegment45T5120D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part11 := savedNatural (columnSegment45T5632D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part12 := savedNatural (columnSegment45T6144D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part13 := savedNatural (columnSegment45T6656D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part14 := savedNatural (columnSegment45T7168D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part15 := savedNatural (columnSegment45T7680D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part16 := savedNatural (columnSegment45T8192D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part17 := savedNatural (columnSegment45T8704D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part18 := savedNatural (columnSegment45T9216D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part19 := savedNatural (columnSegment45T9728D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part20 := savedNatural (columnSegment45T10240D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part21 := savedNatural (columnSegment45T10752D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part22 := savedNatural (columnSegment45T11264D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part23 := savedNatural (columnSegment45T11776D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part24 := savedNatural (columnSegment45T12288D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part25 := savedNatural (columnSegment45T12800D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part26 := savedNatural (columnSegment45T13312D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part27 := savedNatural (columnSegment45T13824D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part28 := savedNatural (columnSegment45T14336D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part29 := savedNatural (columnSegment45T14848D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part30 := savedNatural (columnSegment45T15360D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part31 := savedNatural (columnSegment45T15872D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part32 := savedNatural (columnSegment45T16384D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.part33 := savedNatural (columnSegment45T16896D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.assembled : AtomColumn grid45 15 0 43 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C22Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A43 : AtomColumn grid45 15 0 43 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C6Details
end SourcePackedColumn45C6Details
open SourcePackedColumn45C6Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part0 := savedNatural (columnSegment45T0D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part1 := savedNatural (columnSegment45T512D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part2 := savedNatural (columnSegment45T1024D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part3 := savedNatural (columnSegment45T1536D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part4 := savedNatural (columnSegment45T2048D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part5 := savedNatural (columnSegment45T2560D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part6 := savedNatural (columnSegment45T3072D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part7 := savedNatural (columnSegment45T3584D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part8 := savedNatural (columnSegment45T4096D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part9 := savedNatural (columnSegment45T4608D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part10 := savedNatural (columnSegment45T5120D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part11 := savedNatural (columnSegment45T5632D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part12 := savedNatural (columnSegment45T6144D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part13 := savedNatural (columnSegment45T6656D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part14 := savedNatural (columnSegment45T7168D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part15 := savedNatural (columnSegment45T7680D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part16 := savedNatural (columnSegment45T8192D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part17 := savedNatural (columnSegment45T8704D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part18 := savedNatural (columnSegment45T9216D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part19 := savedNatural (columnSegment45T9728D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part20 := savedNatural (columnSegment45T10240D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part21 := savedNatural (columnSegment45T10752D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part22 := savedNatural (columnSegment45T11264D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part23 := savedNatural (columnSegment45T11776D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part24 := savedNatural (columnSegment45T12288D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part25 := savedNatural (columnSegment45T12800D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part26 := savedNatural (columnSegment45T13312D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part27 := savedNatural (columnSegment45T13824D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part28 := savedNatural (columnSegment45T14336D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part29 := savedNatural (columnSegment45T14848D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part30 := savedNatural (columnSegment45T15360D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part31 := savedNatural (columnSegment45T15872D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part32 := savedNatural (columnSegment45T16384D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.part33 := savedNatural (columnSegment45T16896D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.assembled : AtomColumn grid45 15 0 13 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C6Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A13 : AtomColumn grid45 15 0 13 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C7Details
end SourcePackedColumn45C7Details
open SourcePackedColumn45C7Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part0 := savedNatural (columnSegment45T0D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part1 := savedNatural (columnSegment45T512D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part2 := savedNatural (columnSegment45T1024D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part3 := savedNatural (columnSegment45T1536D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part4 := savedNatural (columnSegment45T2048D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part5 := savedNatural (columnSegment45T2560D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part6 := savedNatural (columnSegment45T3072D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part7 := savedNatural (columnSegment45T3584D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part8 := savedNatural (columnSegment45T4096D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part9 := savedNatural (columnSegment45T4608D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part10 := savedNatural (columnSegment45T5120D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part11 := savedNatural (columnSegment45T5632D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part12 := savedNatural (columnSegment45T6144D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part13 := savedNatural (columnSegment45T6656D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part14 := savedNatural (columnSegment45T7168D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part15 := savedNatural (columnSegment45T7680D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part16 := savedNatural (columnSegment45T8192D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part17 := savedNatural (columnSegment45T8704D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part18 := savedNatural (columnSegment45T9216D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part19 := savedNatural (columnSegment45T9728D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part20 := savedNatural (columnSegment45T10240D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part21 := savedNatural (columnSegment45T10752D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part22 := savedNatural (columnSegment45T11264D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part23 := savedNatural (columnSegment45T11776D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part24 := savedNatural (columnSegment45T12288D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part25 := savedNatural (columnSegment45T12800D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part26 := savedNatural (columnSegment45T13312D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part27 := savedNatural (columnSegment45T13824D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part28 := savedNatural (columnSegment45T14336D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part29 := savedNatural (columnSegment45T14848D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part30 := savedNatural (columnSegment45T15360D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part31 := savedNatural (columnSegment45T15872D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part32 := savedNatural (columnSegment45T16384D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.part33 := savedNatural (columnSegment45T16896D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.assembled : AtomColumn grid45 15 0 14 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C7Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A14 : AtomColumn grid45 15 0 14 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase45P0S0Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤65528)
    (value : {v : ℕ // v=(regionSpec45.evaluateLocal 0 0 u regionGeometry45P0S0 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec45.evaluateLocal 0 0 u regionGeometry45P0S0 d a h).withValue value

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
private noncomputable def lower61440 := store false 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower63488 := store false 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower64512 := store false 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65024 := store false 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65280 := store false 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65408 := store false 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65472 := store false 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65504 := store false 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65520 := store false 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec45.width (regionSpec45.cell 0 0 false) 0 65528 :=
  ((((lower0).join ((lower4096).join (lower8192))).join ((lower12288).join ((lower16384).join (lower20480)))).join (((lower24576).join ((lower28672).join (lower32768))).join ((lower36864).join ((lower40960).join (lower45056))))).join ((((lower49152).join ((lower53248).join (lower57344))).join ((lower61440).join ((lower63488).join (lower64512)))).join (((lower65024).join ((lower65280).join (lower65408))).join ((lower65472).join ((lower65504).join (lower65520)))))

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
private noncomputable def upper61440 := store true 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper63488 := store true 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper64512 := store true 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65024 := store true 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65280 := store true 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65408 := store true 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65472 := store true 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65504 := store true 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65520 := store true 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec45.width (regionSpec45.cell 0 0 true) 0 65528 :=
  ((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join ((upper36864).join ((upper40960).join (upper45056))))).join ((((upper49152).join ((upper53248).join (upper57344))).join ((upper61440).join ((upper63488).join (upper64512)))).join (((upper65024).join ((upper65280).join (upper65408))).join ((upper65472).join ((upper65504).join (upper65520)))))

end Phase45P0S0Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_0_0_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 0 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 0 false Phase45P0S0Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_0_0_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 0 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 0 true Phase45P0S0Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_0_1_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 0 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters45_correct 0 1 false)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_0_1_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 0 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters45_correct 0 1 true)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_1_1_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 1 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters45_correct 1 1 false)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_1_1_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 1 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters45_correct 1 1 true)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase45P1S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤85363)
    (value : {v : ℕ // v=(regionSpec45.evaluateLocal 1 2 u regionGeometry45P1S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec45.evaluateLocal 1 2 u regionGeometry45P1S2 d a h).withValue value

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
private noncomputable def lowerPiece : TargetPiece regionSpec45.width (regionSpec45.cell 1 2 false) 0 85363 :=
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
private noncomputable def upperPiece : TargetPiece regionSpec45.width (regionSpec45.cell 1 2 true) 0 85363 :=
  ((((upper0).join ((upper4096).join (upper8192))).join (((upper12288).join (upper16384)).join ((upper20480).join (upper24576)))).join (((upper28672).join ((upper32768).join (upper36864))).join (((upper40960).join (upper45056)).join ((upper49152).join (upper53248))))).join ((((upper57344).join ((upper61440).join (upper65536))).join (((upper69632).join (upper73728)).join ((upper77824).join (upper81920)))).join (((upper83968).join ((upper84992).join (upper85248))).join (((upper85312).join (upper85344)).join ((upper85360).join (upper85362)))))

end Phase45P1S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_1_2_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 1 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 2 false Phase45P1S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_1_2_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 1 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 2 true Phase45P1S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry45P2S0 : regionSpec45.fullGeometry 2 0 :=
  geo262144_2_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase45P3S0Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤65528)
    (value : {v : ℕ // v=(regionSpec45.evaluateLocal 3 0 u regionGeometry45P3S0 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec45.evaluateLocal 3 0 u regionGeometry45P3S0 d a h).withValue value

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
private noncomputable def lower61440 := store false 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower63488 := store false 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower64512 := store false 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65024 := store false 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65280 := store false 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65408 := store false 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65472 := store false 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65504 := store false 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65520 := store false 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec45.width (regionSpec45.cell 3 0 false) 0 65528 :=
  ((((lower0).join ((lower4096).join (lower8192))).join ((lower12288).join ((lower16384).join (lower20480)))).join (((lower24576).join ((lower28672).join (lower32768))).join ((lower36864).join ((lower40960).join (lower45056))))).join ((((lower49152).join ((lower53248).join (lower57344))).join ((lower61440).join ((lower63488).join (lower64512)))).join (((lower65024).join ((lower65280).join (lower65408))).join ((lower65472).join ((lower65504).join (lower65520)))))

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
private noncomputable def upper61440 := store true 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper63488 := store true 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper64512 := store true 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65024 := store true 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65280 := store true 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65408 := store true 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65472 := store true 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65504 := store true 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65520 := store true 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec45.width (regionSpec45.cell 3 0 true) 0 65528 :=
  ((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join ((upper36864).join ((upper40960).join (upper45056))))).join ((((upper49152).join ((upper53248).join (upper57344))).join ((upper61440).join ((upper63488).join (upper64512)))).join (((upper65024).join ((upper65280).join (upper65408))).join ((upper65472).join ((upper65504).join (upper65520)))))

end Phase45P3S0Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_3_0_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 3 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 3 0 false Phase45P3S0Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_3_0_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 3 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 3 0 true Phase45P3S0Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_3_1_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 3 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters45_correct 3 1 false)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_3_1_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 3 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters45_correct 3 1 true)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry45P2S2 : regionSpec45.fullGeometry 2 2 :=
  geo262144_2_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry45P3S2 : regionSpec45.fullGeometry 3 2 :=
  geo262144_3_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.Boxes PrimePowerAP.Edges

def tierTarget45 (upper : Bool) (j : ℕ) :=
  coverTarget upper 262144 j (enclosedLow seed262144 j) (enclosedEnd seed262144 j)
    24 273 slope45 (fun k => allowance45 k+1) offset45

theorem tier_cell45 (rank : RankBand 45 (10^12/367) wheelStage45.count density45 70)
    {a j n : ℕ} (ha : a < 45) (hc : a.Coprime 45) (hl : 10^11 ≤ n) (hu : n ≤ 10^12)
    (hj : logBin 262144 n=j) {b : Box} (hb : b=ShortInt.shortBox 262144 45 (10^9) a j)
    (low : tierTarget45 false j ≤ b.lo) (high : b.hi ≤ tierTarget45 true j) :
    |FiniteBand.psi 45 a n-(n:ℝ)/(45:ℕ).totient|≤4*Real.sqrt n := by
  obtain ⟨l,u⟩ := bin_enclosure unit262144 hl hu hj
  exact coverTarget_cell slope45 (fun k => allowance45 k+1) offset45 (by decide : 0 < 24) (by decide)
    l u (bin_leading45 hl hu) (bin_model45 rank ha hc (by omega) hu hj hb) low high

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def plan : GroupProduct residueMap45 where
  points := 36
  denominator := 8640
  positive := by decide
  evaluate := evaluate
  recover := recover
  basis c := by
    change Fin 24 at c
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
    · exact basis20
    · exact basis21
    · exact basis22
    · exact basis23

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP


namespace SourceDiscrepancyBlock45Part0Details
end SourceDiscrepancyBlock45Part0Details
open SourceDiscrepancyBlock45Part0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part0Details.part0Certificate : PLift (DiscrepancyRange45 0 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part0Details.part0 : DiscrepancyRange45 0 8 := SourceDiscrepancyBlock45Part0Details.part0Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem discrepancyBlock45_0 : DiscrepancyRange45 0 8 :=
  part0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP


namespace SourceDiscrepancyBlock45Part2Details
end SourceDiscrepancyBlock45Part2Details
open SourceDiscrepancyBlock45Part2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part128Certificate : PLift (DiscrepancyRange45 128 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part128 : DiscrepancyRange45 128 8 := SourceDiscrepancyBlock45Part2Details.part128Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part136Certificate : PLift (DiscrepancyRange45 136 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part136 : DiscrepancyRange45 136 8 := SourceDiscrepancyBlock45Part2Details.part136Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part144Certificate : PLift (DiscrepancyRange45 144 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part144 : DiscrepancyRange45 144 8 := SourceDiscrepancyBlock45Part2Details.part144Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part152Certificate : PLift (DiscrepancyRange45 152 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part152 : DiscrepancyRange45 152 8 := SourceDiscrepancyBlock45Part2Details.part152Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part160Certificate : PLift (DiscrepancyRange45 160 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part160 : DiscrepancyRange45 160 8 := SourceDiscrepancyBlock45Part2Details.part160Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part168Certificate : PLift (DiscrepancyRange45 168 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part168 : DiscrepancyRange45 168 8 := SourceDiscrepancyBlock45Part2Details.part168Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part176Certificate : PLift (DiscrepancyRange45 176 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part176 : DiscrepancyRange45 176 8 := SourceDiscrepancyBlock45Part2Details.part176Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part184Certificate : PLift (DiscrepancyRange45 184 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part184 : DiscrepancyRange45 184 8 := SourceDiscrepancyBlock45Part2Details.part184Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part192Certificate : PLift (DiscrepancyRange45 192 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part192 : DiscrepancyRange45 192 8 := SourceDiscrepancyBlock45Part2Details.part192Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part200Certificate : PLift (DiscrepancyRange45 200 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part200 : DiscrepancyRange45 200 8 := SourceDiscrepancyBlock45Part2Details.part200Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part208Certificate : PLift (DiscrepancyRange45 208 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part208 : DiscrepancyRange45 208 8 := SourceDiscrepancyBlock45Part2Details.part208Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part216Certificate : PLift (DiscrepancyRange45 216 8) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part216 : DiscrepancyRange45 216 8 := SourceDiscrepancyBlock45Part2Details.part216Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDiscrepancyBlock45Part2Details.part224Certificate : PLift (DiscrepancyRange45 224 7) :=
  ⟨rangeOfWalk45 (by decide +kernel)⟩

private theorem SourceDiscrepancyBlock45Part2Details.part224 : DiscrepancyRange45 224 7 := SourceDiscrepancyBlock45Part2Details.part224Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem discrepancyBlock45_2 : DiscrepancyRange45 128 103 :=
  (discrepancyRange45_join (discrepancyRange45_join (discrepancyRange45_join part128 (discrepancyRange45_join part136 part144)) (discrepancyRange45_join part152 (discrepancyRange45_join part160 part168))) (discrepancyRange45_join (discrepancyRange45_join part176 (discrepancyRange45_join part184 part192)) (discrepancyRange45_join (discrepancyRange45_join part200 part208) (discrepancyRange45_join part216 part224))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourceSortedRow45D1Details
end SourceSortedRow45D1Details
open SourceSortedRow45D1Details

private noncomputable def SourceSortedRow45D1Details.columns : (a : ℕ) → Option (AtomColumn grid45 15 0 a)
  | 1 => some compactColumn45A1
  | 2 => some compactColumn45A2
  | 4 => some compactColumn45A4
  | 7 => some compactColumn45A7
  | 8 => some compactColumn45A8
  | 11 => some compactColumn45A11
  | 13 => some compactColumn45A13
  | 14 => some compactColumn45A14
  | 16 => some compactColumn45A16
  | 17 => some compactColumn45A17
  | 19 => some compactColumn45A19
  | 22 => some compactColumn45A22
  | 23 => some compactColumn45A23
  | 26 => some compactColumn45A26
  | 28 => some compactColumn45A28
  | 29 => some compactColumn45A29
  | 31 => some compactColumn45A31
  | 32 => some compactColumn45A32
  | 34 => some compactColumn45A34
  | 37 => some compactColumn45A37
  | 38 => some compactColumn45A38
  | 41 => some compactColumn45A41
  | 43 => some compactColumn45A43
  | 44 => some compactColumn45A44
  | _ => none

noncomputable def row45_1 : GridRow grid45 1 :=
  initialFromSource grid45 (sourceFromColumns columnSegment45T0D15 columns) (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase45P2S0Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤65528)
    (value : {v : ℕ // v=(regionSpec45.evaluateLocal 2 0 u regionGeometry45P2S0 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec45.evaluateLocal 2 0 u regionGeometry45P2S0 d a h).withValue value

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
private noncomputable def lower61440 := store false 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower63488 := store false 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower64512 := store false 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65024 := store false 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65280 := store false 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65408 := store false 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65472 := store false 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65504 := store false 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65520 := store false 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec45.width (regionSpec45.cell 2 0 false) 0 65528 :=
  ((((lower0).join ((lower4096).join (lower8192))).join ((lower12288).join ((lower16384).join (lower20480)))).join (((lower24576).join ((lower28672).join (lower32768))).join ((lower36864).join ((lower40960).join (lower45056))))).join ((((lower49152).join ((lower53248).join (lower57344))).join ((lower61440).join ((lower63488).join (lower64512)))).join (((lower65024).join ((lower65280).join (lower65408))).join ((lower65472).join ((lower65504).join (lower65520)))))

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
private noncomputable def upper61440 := store true 61440 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper63488 := store true 63488 10 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper64512 := store true 64512 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65024 := store true 65024 8 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65280 := store true 65280 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65408 := store true 65408 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65472 := store true 65472 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65504 := store true 65504 4 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65520 := store true 65520 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec45.width (regionSpec45.cell 2 0 true) 0 65528 :=
  ((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join ((upper36864).join ((upper40960).join (upper45056))))).join ((((upper49152).join ((upper53248).join (upper57344))).join ((upper61440).join ((upper63488).join (upper64512)))).join (((upper65024).join ((upper65280).join (upper65408))).join ((upper65472).join ((upper65504).join (upper65520)))))

end Phase45P2S0Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_2_0_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 2 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 2 0 false Phase45P2S0Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_2_0_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 2 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 2 0 true Phase45P2S0Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint45D2 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic45.plan (26*gridSpan grid45 2) t row45_1.data row45_1.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T0 := savedNatural (cyclotomicPoint45D2 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T1 := savedNatural (cyclotomicPoint45D2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T2 := savedNatural (cyclotomicPoint45D2 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T12 := savedNatural (cyclotomicPoint45D2 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T13 := savedNatural (cyclotomicPoint45D2 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T14 := savedNatural (cyclotomicPoint45D2 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T15 := savedNatural (cyclotomicPoint45D2 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T16 := savedNatural (cyclotomicPoint45D2 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T17 := savedNatural (cyclotomicPoint45D2 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T18 := savedNatural (cyclotomicPoint45D2 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T19 := savedNatural (cyclotomicPoint45D2 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T20 := savedNatural (cyclotomicPoint45D2 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T21 := savedNatural (cyclotomicPoint45D2 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T22 := savedNatural (cyclotomicPoint45D2 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T23 := savedNatural (cyclotomicPoint45D2 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T24 := savedNatural (cyclotomicPoint45D2 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T25 := savedNatural (cyclotomicPoint45D2 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T26 := savedNatural (cyclotomicPoint45D2 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T27 := savedNatural (cyclotomicPoint45D2 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T28 := savedNatural (cyclotomicPoint45D2 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T29 := savedNatural (cyclotomicPoint45D2 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T3 := savedNatural (cyclotomicPoint45D2 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T4 := savedNatural (cyclotomicPoint45D2 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T5 := savedNatural (cyclotomicPoint45D2 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T30 := savedNatural (cyclotomicPoint45D2 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T31 := savedNatural (cyclotomicPoint45D2 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T32 := savedNatural (cyclotomicPoint45D2 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T33 := savedNatural (cyclotomicPoint45D2 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T34 := savedNatural (cyclotomicPoint45D2 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T35 := savedNatural (cyclotomicPoint45D2 35)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T6 := savedNatural (cyclotomicPoint45D2 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T7 := savedNatural (cyclotomicPoint45D2 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T8 := savedNatural (cyclotomicPoint45D2 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T9 := savedNatural (cyclotomicPoint45D2 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T10 := savedNatural (cyclotomicPoint45D2 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue45D2T11 := savedNatural (cyclotomicPoint45D2 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples45D2 : ℕ → ℕ
  | 0 => cyclotomicValue45D2T0.val
  | 1 => cyclotomicValue45D2T1.val
  | 2 => cyclotomicValue45D2T2.val
  | 3 => cyclotomicValue45D2T3.val
  | 4 => cyclotomicValue45D2T4.val
  | 5 => cyclotomicValue45D2T5.val
  | 6 => cyclotomicValue45D2T6.val
  | 7 => cyclotomicValue45D2T7.val
  | 8 => cyclotomicValue45D2T8.val
  | 9 => cyclotomicValue45D2T9.val
  | 10 => cyclotomicValue45D2T10.val
  | 11 => cyclotomicValue45D2T11.val
  | 12 => cyclotomicValue45D2T12.val
  | 13 => cyclotomicValue45D2T13.val
  | 14 => cyclotomicValue45D2T14.val
  | 15 => cyclotomicValue45D2T15.val
  | 16 => cyclotomicValue45D2T16.val
  | 17 => cyclotomicValue45D2T17.val
  | 18 => cyclotomicValue45D2T18.val
  | 19 => cyclotomicValue45D2T19.val
  | 20 => cyclotomicValue45D2T20.val
  | 21 => cyclotomicValue45D2T21.val
  | 22 => cyclotomicValue45D2T22.val
  | 23 => cyclotomicValue45D2T23.val
  | 24 => cyclotomicValue45D2T24.val
  | 25 => cyclotomicValue45D2T25.val
  | 26 => cyclotomicValue45D2T26.val
  | 27 => cyclotomicValue45D2T27.val
  | 28 => cyclotomicValue45D2T28.val
  | 29 => cyclotomicValue45D2T29.val
  | 30 => cyclotomicValue45D2T30.val
  | 31 => cyclotomicValue45D2T31.val
  | 32 => cyclotomicValue45D2T32.val
  | 33 => cyclotomicValue45D2T33.val
  | 34 => cyclotomicValue45D2T34.val
  | 35 => cyclotomicValue45D2T35.val
  | _ => 0

private theorem storedPoints45D2 : ∀ t : Fin 36, cyclotomicSamples45D2 t.val = cyclotomicPoint45D2 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue45D2T0.property
    | ⟨1, _⟩ => cyclotomicValue45D2T1.property
    | ⟨2, _⟩ => cyclotomicValue45D2T2.property
    | ⟨3, _⟩ => cyclotomicValue45D2T3.property
    | ⟨4, _⟩ => cyclotomicValue45D2T4.property
    | ⟨5, _⟩ => cyclotomicValue45D2T5.property
    | ⟨6, _⟩ => cyclotomicValue45D2T6.property
    | ⟨7, _⟩ => cyclotomicValue45D2T7.property
    | ⟨8, _⟩ => cyclotomicValue45D2T8.property
    | ⟨9, _⟩ => cyclotomicValue45D2T9.property
    | ⟨10, _⟩ => cyclotomicValue45D2T10.property
    | ⟨11, _⟩ => cyclotomicValue45D2T11.property
    | ⟨12, _⟩ => cyclotomicValue45D2T12.property
    | ⟨13, _⟩ => cyclotomicValue45D2T13.property
    | ⟨14, _⟩ => cyclotomicValue45D2T14.property
    | ⟨15, _⟩ => cyclotomicValue45D2T15.property
    | ⟨16, _⟩ => cyclotomicValue45D2T16.property
    | ⟨17, _⟩ => cyclotomicValue45D2T17.property
    | ⟨18, _⟩ => cyclotomicValue45D2T18.property
    | ⟨19, _⟩ => cyclotomicValue45D2T19.property
    | ⟨20, _⟩ => cyclotomicValue45D2T20.property
    | ⟨21, _⟩ => cyclotomicValue45D2T21.property
    | ⟨22, _⟩ => cyclotomicValue45D2T22.property
    | ⟨23, _⟩ => cyclotomicValue45D2T23.property
    | ⟨24, _⟩ => cyclotomicValue45D2T24.property
    | ⟨25, _⟩ => cyclotomicValue45D2T25.property
    | ⟨26, _⟩ => cyclotomicValue45D2T26.property
    | ⟨27, _⟩ => cyclotomicValue45D2T27.property
    | ⟨28, _⟩ => cyclotomicValue45D2T28.property
    | ⟨29, _⟩ => cyclotomicValue45D2T29.property
    | ⟨30, _⟩ => cyclotomicValue45D2T30.property
    | ⟨31, _⟩ => cyclotomicValue45D2T31.property
    | ⟨32, _⟩ => cyclotomicValue45D2T32.property
    | ⟨33, _⟩ => cyclotomicValue45D2T33.property
    | ⟨34, _⟩ => cyclotomicValue45D2T34.property
    | ⟨35, _⟩ => cyclotomicValue45D2T35.property
    | ⟨k+36, hk⟩ => False.elim (by change k+36 < 36 at hk; omega)

noncomputable def cyclotomicProduct45D2 : GridRow grid45 2 :=
  GroupProduct.signedRow (grid:=grid45) (a:=1) (b:=1) Cyclotomic45.plan row45_1 row45_1 true (fun _ => rfl) cyclotomicSamples45D2 (fun t ht => storedPoints45D2 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn45D2C0 := savedNatural (GroupProduct.signedResult Cyclotomic45.plan (26*gridSpan grid45 2) 0 cyclotomicSamples45D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn45D2C1 := savedNatural (GroupProduct.signedResult Cyclotomic45.plan (26*gridSpan grid45 2) 1 cyclotomicSamples45D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn45D2C2 := savedNatural (GroupProduct.signedResult Cyclotomic45.plan (26*gridSpan grid45 2) 2 cyclotomicSamples45D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn45D2C9 := savedNatural (GroupProduct.signedResult Cyclotomic45.plan (26*gridSpan grid45 2) 9 cyclotomicSamples45D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn45D2C10 := savedNatural (GroupProduct.signedResult Cyclotomic45.plan (26*gridSpan grid45 2) 10 cyclotomicSamples45D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn45D2C11 := savedNatural (GroupProduct.signedResult Cyclotomic45.plan (26*gridSpan grid45 2) 11 cyclotomicSamples45D2)

end Goldbach.SmallCompositeAP.SortedRows
end

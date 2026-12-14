import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources29
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources3
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources38
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources45

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C0P3S0K2False :=
  binFromAdjacent9 savedRow9_2 (referenceScalar9 ⟨1,by decide⟩) (by decide) 0 0 3 0 0 0 false (by decide) (by decide) (by decide) binMoment9C0P0S0K2False (savedNatural (adjacentSample9 savedRow9_2 0 3 0 (refinedLayout9.firstBin 0 0+4*0) 0 false binMoment9C0P0S0K2False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C0P3S0K2True :=
  binFromAdjacent9 savedRow9_2 (referenceScalar9 ⟨1,by decide⟩) (by decide) 0 0 3 0 0 0 true (by decide) (by decide) (by decide) binMoment9C0P0S0K2True (savedNatural (adjacentSample9 savedRow9_2 0 3 0 (refinedLayout9.firstBin 0 0+4*0) 0 true binMoment9C0P0S0K2True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def assembleSegments45 {a : ℕ} (ha : a < 45)
    (part0 : {v : ℕ // v=columnSegment45T0D9.data a})
    (part1 : {v : ℕ // v=columnSegment45T512D9.data a})
    (part2 : {v : ℕ // v=columnSegment45T1024D9.data a})
    (part3 : {v : ℕ // v=columnSegment45T1536D9.data a})
    (part4 : {v : ℕ // v=columnSegment45T2048D9.data a})
    (part5 : {v : ℕ // v=columnSegment45T2560D9.data a})
    (part6 : {v : ℕ // v=columnSegment45T3072D9.data a})
    (part7 : {v : ℕ // v=columnSegment45T3584D9.data a})
    (part8 : {v : ℕ // v=columnSegment45T4096D9.data a})
    (part9 : {v : ℕ // v=columnSegment45T4608D9.data a})
    (part10 : {v : ℕ // v=columnSegment45T5120D9.data a})
    (part11 : {v : ℕ // v=columnSegment45T5632D9.data a})
    (part12 : {v : ℕ // v=columnSegment45T6144D9.data a})
    (part13 : {v : ℕ // v=columnSegment45T6656D9.data a})
    (part14 : {v : ℕ // v=columnSegment45T7168D9.data a})
    (part15 : {v : ℕ // v=columnSegment45T7680D9.data a})
    (part16 : {v : ℕ // v=columnSegment45T8192D9.data a})
    (part17 : {v : ℕ // v=columnSegment45T8704D9.data a})
    (part18 : {v : ℕ // v=columnSegment45T9216D9.data a})
    (part19 : {v : ℕ // v=columnSegment45T9728D9.data a})
    (part20 : {v : ℕ // v=columnSegment45T10240D9.data a})
    (part21 : {v : ℕ // v=columnSegment45T10752D9.data a})
    (part22 : {v : ℕ // v=columnSegment45T11264D9.data a})
    (part23 : {v : ℕ // v=columnSegment45T11776D9.data a})
    (part24 : {v : ℕ // v=columnSegment45T12288D9.data a})
    (part25 : {v : ℕ // v=columnSegment45T12800D9.data a})
    (part26 : {v : ℕ // v=columnSegment45T13312D9.data a})
    (part27 : {v : ℕ // v=columnSegment45T13824D9.data a})
    (part28 : {v : ℕ // v=columnSegment45T14336D9.data a})
    (part29 : {v : ℕ // v=columnSegment45T14848D9.data a})
    (part30 : {v : ℕ // v=columnSegment45T15360D9.data a})
    (part31 : {v : ℕ // v=columnSegment45T15872D9.data a})
    (part32 : {v : ℕ // v=columnSegment45T16384D9.data a})
    (part33 : {v : ℕ // v=columnSegment45T16896D9.data a}) : AtomColumn grid45 15 0 a :=
  (combineColumns (g:=grid45) (d:=14) (t:=0) (a:=a)
    (combineColumns (g:=grid45) (d:=13) (t:=0) (a:=a)
      (combineColumns (g:=grid45) (d:=12) (t:=0) (a:=a)
        (combineColumns (g:=grid45) (d:=11) (t:=0) (a:=a)
          (combineColumns (g:=grid45) (d:=10) (t:=0) (a:=a)
            (combineColumns (g:=grid45) (d:=9) (t:=0) (a:=a)
              (columnOfSource columnSegment45T0D9 ha part0)
              (columnOfSource columnSegment45T512D9 ha part1))
            (combineColumns (g:=grid45) (d:=9) (t:=1024) (a:=a)
              (columnOfSource columnSegment45T1024D9 ha part2)
              (columnOfSource columnSegment45T1536D9 ha part3)))
          (combineColumns (g:=grid45) (d:=10) (t:=2048) (a:=a)
            (combineColumns (g:=grid45) (d:=9) (t:=2048) (a:=a)
              (columnOfSource columnSegment45T2048D9 ha part4)
              (columnOfSource columnSegment45T2560D9 ha part5))
            (combineColumns (g:=grid45) (d:=9) (t:=3072) (a:=a)
              (columnOfSource columnSegment45T3072D9 ha part6)
              (columnOfSource columnSegment45T3584D9 ha part7))))
        (combineColumns (g:=grid45) (d:=11) (t:=4096) (a:=a)
          (combineColumns (g:=grid45) (d:=10) (t:=4096) (a:=a)
            (combineColumns (g:=grid45) (d:=9) (t:=4096) (a:=a)
              (columnOfSource columnSegment45T4096D9 ha part8)
              (columnOfSource columnSegment45T4608D9 ha part9))
            (combineColumns (g:=grid45) (d:=9) (t:=5120) (a:=a)
              (columnOfSource columnSegment45T5120D9 ha part10)
              (columnOfSource columnSegment45T5632D9 ha part11)))
          (combineColumns (g:=grid45) (d:=10) (t:=6144) (a:=a)
            (combineColumns (g:=grid45) (d:=9) (t:=6144) (a:=a)
              (columnOfSource columnSegment45T6144D9 ha part12)
              (columnOfSource columnSegment45T6656D9 ha part13))
            (combineColumns (g:=grid45) (d:=9) (t:=7168) (a:=a)
              (columnOfSource columnSegment45T7168D9 ha part14)
              (columnOfSource columnSegment45T7680D9 ha part15)))))
      (combineColumns (g:=grid45) (d:=12) (t:=8192) (a:=a)
        (combineColumns (g:=grid45) (d:=11) (t:=8192) (a:=a)
          (combineColumns (g:=grid45) (d:=10) (t:=8192) (a:=a)
            (combineColumns (g:=grid45) (d:=9) (t:=8192) (a:=a)
              (columnOfSource columnSegment45T8192D9 ha part16)
              (columnOfSource columnSegment45T8704D9 ha part17))
            (combineColumns (g:=grid45) (d:=9) (t:=9216) (a:=a)
              (columnOfSource columnSegment45T9216D9 ha part18)
              (columnOfSource columnSegment45T9728D9 ha part19)))
          (combineColumns (g:=grid45) (d:=10) (t:=10240) (a:=a)
            (combineColumns (g:=grid45) (d:=9) (t:=10240) (a:=a)
              (columnOfSource columnSegment45T10240D9 ha part20)
              (columnOfSource columnSegment45T10752D9 ha part21))
            (combineColumns (g:=grid45) (d:=9) (t:=11264) (a:=a)
              (columnOfSource columnSegment45T11264D9 ha part22)
              (columnOfSource columnSegment45T11776D9 ha part23))))
        (combineColumns (g:=grid45) (d:=11) (t:=12288) (a:=a)
          (combineColumns (g:=grid45) (d:=10) (t:=12288) (a:=a)
            (combineColumns (g:=grid45) (d:=9) (t:=12288) (a:=a)
              (columnOfSource columnSegment45T12288D9 ha part24)
              (columnOfSource columnSegment45T12800D9 ha part25))
            (combineColumns (g:=grid45) (d:=9) (t:=13312) (a:=a)
              (columnOfSource columnSegment45T13312D9 ha part26)
              (columnOfSource columnSegment45T13824D9 ha part27)))
          (combineColumns (g:=grid45) (d:=10) (t:=14336) (a:=a)
            (combineColumns (g:=grid45) (d:=9) (t:=14336) (a:=a)
              (columnOfSource columnSegment45T14336D9 ha part28)
              (columnOfSource columnSegment45T14848D9 ha part29))
            (combineColumns (g:=grid45) (d:=9) (t:=15360) (a:=a)
              (columnOfSource columnSegment45T15360D9 ha part30)
              (columnOfSource columnSegment45T15872D9 ha part31))))))
    (combineColumns (g:=grid45) (d:=13) (t:=16384) (a:=a)
      (combineColumns (g:=grid45) (d:=12) (t:=16384) (a:=a)
        (combineColumns (g:=grid45) (d:=11) (t:=16384) (a:=a)
          (combineColumns (g:=grid45) (d:=10) (t:=16384) (a:=a)
            (combineColumns (g:=grid45) (d:=9) (t:=16384) (a:=a)
              (columnOfSource columnSegment45T16384D9 ha part32)
              (columnOfSource columnSegment45T16896D9 ha part33))
            (emptyColumn (d:=10) (t:=17408) (a:=a) grid45 ha (by decide)))
          (emptyColumn (d:=11) (t:=18432) (a:=a) grid45 ha (by decide)))
        (emptyColumn (d:=12) (t:=20480) (a:=a) grid45 ha (by decide)))
      (emptyColumn (d:=13) (t:=24576) (a:=a) grid45 ha (by decide))))

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis1Certificate : PLift (∀ i j : Fin 24, expression 1 i.val j.val = coefficient 1 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis1 : ∀ i j : Fin 24, expression 1 i.val j.val = coefficient 1 i.val j.val := basis1Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis10Certificate : PLift (∀ i j : Fin 24, expression 10 i.val j.val = coefficient 10 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis10 : ∀ i j : Fin 24, expression 10 i.val j.val = coefficient 10 i.val j.val := basis10Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis12Certificate : PLift (∀ i j : Fin 24, expression 12 i.val j.val = coefficient 12 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis12 : ∀ i j : Fin 24, expression 12 i.val j.val = coefficient 12 i.val j.val := basis12Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis16Certificate : PLift (∀ i j : Fin 24, expression 16 i.val j.val = coefficient 16 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis16 : ∀ i j : Fin 24, expression 16 i.val j.val = coefficient 16 i.val j.val := basis16Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis19Certificate : PLift (∀ i j : Fin 24, expression 19 i.val j.val = coefficient 19 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis19 : ∀ i j : Fin 24, expression 19 i.val j.val = coefficient 19 i.val j.val := basis19Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis20Certificate : PLift (∀ i j : Fin 24, expression 20 i.val j.val = coefficient 20 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis20 : ∀ i j : Fin 24, expression 20 i.val j.val = coefficient 20 i.val j.val := basis20Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis22Certificate : PLift (∀ i j : Fin 24, expression 22 i.val j.val = coefficient 22 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis22 : ∀ i j : Fin 24, expression 22 i.val j.val = coefficient 22 i.val j.val := basis22Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis23Certificate : PLift (∀ i j : Fin 24, expression 23 i.val j.val = coefficient 23 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis23 : ∀ i j : Fin 24, expression 23 i.val j.val = coefficient 23 i.val j.val := basis23Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis4Certificate : PLift (∀ i j : Fin 24, expression 4 i.val j.val = coefficient 4 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis4 : ∀ i j : Fin 24, expression 4 i.val j.val = coefficient 4 i.val j.val := basis4Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis6Certificate : PLift (∀ i j : Fin 24, expression 6 i.val j.val = coefficient 6 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis6 : ∀ i j : Fin 24, expression 6 i.val j.val = coefficient 6 i.val j.val := basis6Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis8Certificate : PLift (∀ i j : Fin 24, expression 8 i.val j.val = coefficient 8 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis8 : ∀ i j : Fin 24, expression 8 i.val j.val = coefficient 8 i.val j.val := basis8Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis9Certificate : PLift (∀ i j : Fin 24, expression 9 i.val j.val = coefficient 9 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis9 : ∀ i j : Fin 24, expression 9 i.val j.val = coefficient 9 i.val j.val := basis9Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At192Certificate : PLift (DiscrepancyRange33 192 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At192 : DiscrepancyRange33 192 32 := rankRun33At192Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry45P3S0 : regionSpec45.fullGeometry 3 0 :=
  geo262144_3_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C0Details
end SourcePackedColumn45C0Details
open SourcePackedColumn45C0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part0 := savedNatural (columnSegment45T0D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part1 := savedNatural (columnSegment45T512D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part2 := savedNatural (columnSegment45T1024D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part3 := savedNatural (columnSegment45T1536D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part4 := savedNatural (columnSegment45T2048D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part5 := savedNatural (columnSegment45T2560D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part6 := savedNatural (columnSegment45T3072D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part7 := savedNatural (columnSegment45T3584D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part8 := savedNatural (columnSegment45T4096D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part9 := savedNatural (columnSegment45T4608D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part10 := savedNatural (columnSegment45T5120D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part11 := savedNatural (columnSegment45T5632D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part12 := savedNatural (columnSegment45T6144D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part13 := savedNatural (columnSegment45T6656D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part14 := savedNatural (columnSegment45T7168D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part15 := savedNatural (columnSegment45T7680D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part16 := savedNatural (columnSegment45T8192D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part17 := savedNatural (columnSegment45T8704D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part18 := savedNatural (columnSegment45T9216D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part19 := savedNatural (columnSegment45T9728D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part20 := savedNatural (columnSegment45T10240D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part21 := savedNatural (columnSegment45T10752D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part22 := savedNatural (columnSegment45T11264D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part23 := savedNatural (columnSegment45T11776D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part24 := savedNatural (columnSegment45T12288D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part25 := savedNatural (columnSegment45T12800D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part26 := savedNatural (columnSegment45T13312D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part27 := savedNatural (columnSegment45T13824D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part28 := savedNatural (columnSegment45T14336D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part29 := savedNatural (columnSegment45T14848D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part30 := savedNatural (columnSegment45T15360D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part31 := savedNatural (columnSegment45T15872D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part32 := savedNatural (columnSegment45T16384D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.part33 := savedNatural (columnSegment45T16896D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.assembled : AtomColumn grid45 15 0 1 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C0Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A1 : AtomColumn grid45 15 0 1 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C1Details
end SourcePackedColumn45C1Details
open SourcePackedColumn45C1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part0 := savedNatural (columnSegment45T0D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part1 := savedNatural (columnSegment45T512D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part2 := savedNatural (columnSegment45T1024D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part3 := savedNatural (columnSegment45T1536D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part4 := savedNatural (columnSegment45T2048D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part5 := savedNatural (columnSegment45T2560D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part6 := savedNatural (columnSegment45T3072D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part7 := savedNatural (columnSegment45T3584D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part8 := savedNatural (columnSegment45T4096D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part9 := savedNatural (columnSegment45T4608D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part10 := savedNatural (columnSegment45T5120D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part11 := savedNatural (columnSegment45T5632D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part12 := savedNatural (columnSegment45T6144D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part13 := savedNatural (columnSegment45T6656D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part14 := savedNatural (columnSegment45T7168D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part15 := savedNatural (columnSegment45T7680D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part16 := savedNatural (columnSegment45T8192D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part17 := savedNatural (columnSegment45T8704D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part18 := savedNatural (columnSegment45T9216D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part19 := savedNatural (columnSegment45T9728D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part20 := savedNatural (columnSegment45T10240D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part21 := savedNatural (columnSegment45T10752D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part22 := savedNatural (columnSegment45T11264D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part23 := savedNatural (columnSegment45T11776D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part24 := savedNatural (columnSegment45T12288D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part25 := savedNatural (columnSegment45T12800D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part26 := savedNatural (columnSegment45T13312D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part27 := savedNatural (columnSegment45T13824D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part28 := savedNatural (columnSegment45T14336D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part29 := savedNatural (columnSegment45T14848D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part30 := savedNatural (columnSegment45T15360D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part31 := savedNatural (columnSegment45T15872D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part32 := savedNatural (columnSegment45T16384D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.part33 := savedNatural (columnSegment45T16896D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.assembled : AtomColumn grid45 15 0 2 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C1Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A2 : AtomColumn grid45 15 0 2 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C14Details
end SourcePackedColumn45C14Details
open SourcePackedColumn45C14Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part0 := savedNatural (columnSegment45T0D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part1 := savedNatural (columnSegment45T512D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part2 := savedNatural (columnSegment45T1024D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part3 := savedNatural (columnSegment45T1536D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part4 := savedNatural (columnSegment45T2048D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part5 := savedNatural (columnSegment45T2560D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part6 := savedNatural (columnSegment45T3072D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part7 := savedNatural (columnSegment45T3584D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part8 := savedNatural (columnSegment45T4096D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part9 := savedNatural (columnSegment45T4608D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part10 := savedNatural (columnSegment45T5120D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part11 := savedNatural (columnSegment45T5632D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part12 := savedNatural (columnSegment45T6144D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part13 := savedNatural (columnSegment45T6656D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part14 := savedNatural (columnSegment45T7168D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part15 := savedNatural (columnSegment45T7680D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part16 := savedNatural (columnSegment45T8192D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part17 := savedNatural (columnSegment45T8704D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part18 := savedNatural (columnSegment45T9216D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part19 := savedNatural (columnSegment45T9728D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part20 := savedNatural (columnSegment45T10240D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part21 := savedNatural (columnSegment45T10752D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part22 := savedNatural (columnSegment45T11264D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part23 := savedNatural (columnSegment45T11776D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part24 := savedNatural (columnSegment45T12288D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part25 := savedNatural (columnSegment45T12800D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part26 := savedNatural (columnSegment45T13312D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part27 := savedNatural (columnSegment45T13824D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part28 := savedNatural (columnSegment45T14336D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part29 := savedNatural (columnSegment45T14848D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part30 := savedNatural (columnSegment45T15360D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part31 := savedNatural (columnSegment45T15872D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part32 := savedNatural (columnSegment45T16384D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.part33 := savedNatural (columnSegment45T16896D9.data 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.assembled : AtomColumn grid45 15 0 28 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C14Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A28 : AtomColumn grid45 15 0 28 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C15Details
end SourcePackedColumn45C15Details
open SourcePackedColumn45C15Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part0 := savedNatural (columnSegment45T0D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part1 := savedNatural (columnSegment45T512D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part2 := savedNatural (columnSegment45T1024D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part3 := savedNatural (columnSegment45T1536D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part4 := savedNatural (columnSegment45T2048D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part5 := savedNatural (columnSegment45T2560D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part6 := savedNatural (columnSegment45T3072D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part7 := savedNatural (columnSegment45T3584D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part8 := savedNatural (columnSegment45T4096D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part9 := savedNatural (columnSegment45T4608D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part10 := savedNatural (columnSegment45T5120D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part11 := savedNatural (columnSegment45T5632D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part12 := savedNatural (columnSegment45T6144D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part13 := savedNatural (columnSegment45T6656D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part14 := savedNatural (columnSegment45T7168D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part15 := savedNatural (columnSegment45T7680D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part16 := savedNatural (columnSegment45T8192D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part17 := savedNatural (columnSegment45T8704D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part18 := savedNatural (columnSegment45T9216D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part19 := savedNatural (columnSegment45T9728D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part20 := savedNatural (columnSegment45T10240D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part21 := savedNatural (columnSegment45T10752D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part22 := savedNatural (columnSegment45T11264D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part23 := savedNatural (columnSegment45T11776D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part24 := savedNatural (columnSegment45T12288D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part25 := savedNatural (columnSegment45T12800D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part26 := savedNatural (columnSegment45T13312D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part27 := savedNatural (columnSegment45T13824D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part28 := savedNatural (columnSegment45T14336D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part29 := savedNatural (columnSegment45T14848D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part30 := savedNatural (columnSegment45T15360D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part31 := savedNatural (columnSegment45T15872D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part32 := savedNatural (columnSegment45T16384D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.part33 := savedNatural (columnSegment45T16896D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.assembled : AtomColumn grid45 15 0 29 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C15Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A29 : AtomColumn grid45 15 0 29 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C16Details
end SourcePackedColumn45C16Details
open SourcePackedColumn45C16Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part0 := savedNatural (columnSegment45T0D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part1 := savedNatural (columnSegment45T512D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part2 := savedNatural (columnSegment45T1024D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part3 := savedNatural (columnSegment45T1536D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part4 := savedNatural (columnSegment45T2048D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part5 := savedNatural (columnSegment45T2560D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part6 := savedNatural (columnSegment45T3072D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part7 := savedNatural (columnSegment45T3584D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part8 := savedNatural (columnSegment45T4096D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part9 := savedNatural (columnSegment45T4608D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part10 := savedNatural (columnSegment45T5120D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part11 := savedNatural (columnSegment45T5632D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part12 := savedNatural (columnSegment45T6144D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part13 := savedNatural (columnSegment45T6656D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part14 := savedNatural (columnSegment45T7168D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part15 := savedNatural (columnSegment45T7680D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part16 := savedNatural (columnSegment45T8192D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part17 := savedNatural (columnSegment45T8704D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part18 := savedNatural (columnSegment45T9216D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part19 := savedNatural (columnSegment45T9728D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part20 := savedNatural (columnSegment45T10240D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part21 := savedNatural (columnSegment45T10752D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part22 := savedNatural (columnSegment45T11264D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part23 := savedNatural (columnSegment45T11776D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part24 := savedNatural (columnSegment45T12288D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part25 := savedNatural (columnSegment45T12800D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part26 := savedNatural (columnSegment45T13312D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part27 := savedNatural (columnSegment45T13824D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part28 := savedNatural (columnSegment45T14336D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part29 := savedNatural (columnSegment45T14848D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part30 := savedNatural (columnSegment45T15360D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part31 := savedNatural (columnSegment45T15872D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part32 := savedNatural (columnSegment45T16384D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.part33 := savedNatural (columnSegment45T16896D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.assembled : AtomColumn grid45 15 0 31 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C16Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A31 : AtomColumn grid45 15 0 31 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C17Details
end SourcePackedColumn45C17Details
open SourcePackedColumn45C17Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part0 := savedNatural (columnSegment45T0D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part1 := savedNatural (columnSegment45T512D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part2 := savedNatural (columnSegment45T1024D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part3 := savedNatural (columnSegment45T1536D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part4 := savedNatural (columnSegment45T2048D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part5 := savedNatural (columnSegment45T2560D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part6 := savedNatural (columnSegment45T3072D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part7 := savedNatural (columnSegment45T3584D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part8 := savedNatural (columnSegment45T4096D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part9 := savedNatural (columnSegment45T4608D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part10 := savedNatural (columnSegment45T5120D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part11 := savedNatural (columnSegment45T5632D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part12 := savedNatural (columnSegment45T6144D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part13 := savedNatural (columnSegment45T6656D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part14 := savedNatural (columnSegment45T7168D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part15 := savedNatural (columnSegment45T7680D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part16 := savedNatural (columnSegment45T8192D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part17 := savedNatural (columnSegment45T8704D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part18 := savedNatural (columnSegment45T9216D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part19 := savedNatural (columnSegment45T9728D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part20 := savedNatural (columnSegment45T10240D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part21 := savedNatural (columnSegment45T10752D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part22 := savedNatural (columnSegment45T11264D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part23 := savedNatural (columnSegment45T11776D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part24 := savedNatural (columnSegment45T12288D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part25 := savedNatural (columnSegment45T12800D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part26 := savedNatural (columnSegment45T13312D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part27 := savedNatural (columnSegment45T13824D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part28 := savedNatural (columnSegment45T14336D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part29 := savedNatural (columnSegment45T14848D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part30 := savedNatural (columnSegment45T15360D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part31 := savedNatural (columnSegment45T15872D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part32 := savedNatural (columnSegment45T16384D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.part33 := savedNatural (columnSegment45T16896D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.assembled : AtomColumn grid45 15 0 32 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C17Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A32 : AtomColumn grid45 15 0 32 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C18Details
end SourcePackedColumn45C18Details
open SourcePackedColumn45C18Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part0 := savedNatural (columnSegment45T0D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part1 := savedNatural (columnSegment45T512D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part2 := savedNatural (columnSegment45T1024D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part3 := savedNatural (columnSegment45T1536D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part4 := savedNatural (columnSegment45T2048D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part5 := savedNatural (columnSegment45T2560D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part6 := savedNatural (columnSegment45T3072D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part7 := savedNatural (columnSegment45T3584D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part8 := savedNatural (columnSegment45T4096D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part9 := savedNatural (columnSegment45T4608D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part10 := savedNatural (columnSegment45T5120D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part11 := savedNatural (columnSegment45T5632D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part12 := savedNatural (columnSegment45T6144D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part13 := savedNatural (columnSegment45T6656D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part14 := savedNatural (columnSegment45T7168D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part15 := savedNatural (columnSegment45T7680D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part16 := savedNatural (columnSegment45T8192D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part17 := savedNatural (columnSegment45T8704D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part18 := savedNatural (columnSegment45T9216D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part19 := savedNatural (columnSegment45T9728D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part20 := savedNatural (columnSegment45T10240D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part21 := savedNatural (columnSegment45T10752D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part22 := savedNatural (columnSegment45T11264D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part23 := savedNatural (columnSegment45T11776D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part24 := savedNatural (columnSegment45T12288D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part25 := savedNatural (columnSegment45T12800D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part26 := savedNatural (columnSegment45T13312D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part27 := savedNatural (columnSegment45T13824D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part28 := savedNatural (columnSegment45T14336D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part29 := savedNatural (columnSegment45T14848D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part30 := savedNatural (columnSegment45T15360D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part31 := savedNatural (columnSegment45T15872D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part32 := savedNatural (columnSegment45T16384D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.part33 := savedNatural (columnSegment45T16896D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.assembled : AtomColumn grid45 15 0 34 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C18Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A34 : AtomColumn grid45 15 0 34 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C19Details
end SourcePackedColumn45C19Details
open SourcePackedColumn45C19Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part0 := savedNatural (columnSegment45T0D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part1 := savedNatural (columnSegment45T512D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part2 := savedNatural (columnSegment45T1024D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part3 := savedNatural (columnSegment45T1536D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part4 := savedNatural (columnSegment45T2048D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part5 := savedNatural (columnSegment45T2560D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part6 := savedNatural (columnSegment45T3072D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part7 := savedNatural (columnSegment45T3584D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part8 := savedNatural (columnSegment45T4096D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part9 := savedNatural (columnSegment45T4608D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part10 := savedNatural (columnSegment45T5120D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part11 := savedNatural (columnSegment45T5632D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part12 := savedNatural (columnSegment45T6144D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part13 := savedNatural (columnSegment45T6656D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part14 := savedNatural (columnSegment45T7168D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part15 := savedNatural (columnSegment45T7680D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part16 := savedNatural (columnSegment45T8192D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part17 := savedNatural (columnSegment45T8704D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part18 := savedNatural (columnSegment45T9216D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part19 := savedNatural (columnSegment45T9728D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part20 := savedNatural (columnSegment45T10240D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part21 := savedNatural (columnSegment45T10752D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part22 := savedNatural (columnSegment45T11264D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part23 := savedNatural (columnSegment45T11776D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part24 := savedNatural (columnSegment45T12288D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part25 := savedNatural (columnSegment45T12800D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part26 := savedNatural (columnSegment45T13312D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part27 := savedNatural (columnSegment45T13824D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part28 := savedNatural (columnSegment45T14336D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part29 := savedNatural (columnSegment45T14848D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part30 := savedNatural (columnSegment45T15360D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part31 := savedNatural (columnSegment45T15872D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part32 := savedNatural (columnSegment45T16384D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.part33 := savedNatural (columnSegment45T16896D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.assembled : AtomColumn grid45 15 0 37 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C19Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A37 : AtomColumn grid45 15 0 37 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C20Details
end SourcePackedColumn45C20Details
open SourcePackedColumn45C20Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part0 := savedNatural (columnSegment45T0D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part1 := savedNatural (columnSegment45T512D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part2 := savedNatural (columnSegment45T1024D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part3 := savedNatural (columnSegment45T1536D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part4 := savedNatural (columnSegment45T2048D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part5 := savedNatural (columnSegment45T2560D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part6 := savedNatural (columnSegment45T3072D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part7 := savedNatural (columnSegment45T3584D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part8 := savedNatural (columnSegment45T4096D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part9 := savedNatural (columnSegment45T4608D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part10 := savedNatural (columnSegment45T5120D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part11 := savedNatural (columnSegment45T5632D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part12 := savedNatural (columnSegment45T6144D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part13 := savedNatural (columnSegment45T6656D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part14 := savedNatural (columnSegment45T7168D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part15 := savedNatural (columnSegment45T7680D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part16 := savedNatural (columnSegment45T8192D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part17 := savedNatural (columnSegment45T8704D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part18 := savedNatural (columnSegment45T9216D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part19 := savedNatural (columnSegment45T9728D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part20 := savedNatural (columnSegment45T10240D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part21 := savedNatural (columnSegment45T10752D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part22 := savedNatural (columnSegment45T11264D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part23 := savedNatural (columnSegment45T11776D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part24 := savedNatural (columnSegment45T12288D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part25 := savedNatural (columnSegment45T12800D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part26 := savedNatural (columnSegment45T13312D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part27 := savedNatural (columnSegment45T13824D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part28 := savedNatural (columnSegment45T14336D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part29 := savedNatural (columnSegment45T14848D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part30 := savedNatural (columnSegment45T15360D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part31 := savedNatural (columnSegment45T15872D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part32 := savedNatural (columnSegment45T16384D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.part33 := savedNatural (columnSegment45T16896D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.assembled : AtomColumn grid45 15 0 38 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C20Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A38 : AtomColumn grid45 15 0 38 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C23Details
end SourcePackedColumn45C23Details
open SourcePackedColumn45C23Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part0 := savedNatural (columnSegment45T0D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part1 := savedNatural (columnSegment45T512D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part2 := savedNatural (columnSegment45T1024D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part3 := savedNatural (columnSegment45T1536D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part4 := savedNatural (columnSegment45T2048D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part5 := savedNatural (columnSegment45T2560D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part6 := savedNatural (columnSegment45T3072D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part7 := savedNatural (columnSegment45T3584D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part8 := savedNatural (columnSegment45T4096D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part9 := savedNatural (columnSegment45T4608D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part10 := savedNatural (columnSegment45T5120D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part11 := savedNatural (columnSegment45T5632D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part12 := savedNatural (columnSegment45T6144D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part13 := savedNatural (columnSegment45T6656D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part14 := savedNatural (columnSegment45T7168D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part15 := savedNatural (columnSegment45T7680D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part16 := savedNatural (columnSegment45T8192D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part17 := savedNatural (columnSegment45T8704D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part18 := savedNatural (columnSegment45T9216D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part19 := savedNatural (columnSegment45T9728D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part20 := savedNatural (columnSegment45T10240D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part21 := savedNatural (columnSegment45T10752D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part22 := savedNatural (columnSegment45T11264D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part23 := savedNatural (columnSegment45T11776D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part24 := savedNatural (columnSegment45T12288D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part25 := savedNatural (columnSegment45T12800D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part26 := savedNatural (columnSegment45T13312D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part27 := savedNatural (columnSegment45T13824D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part28 := savedNatural (columnSegment45T14336D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part29 := savedNatural (columnSegment45T14848D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part30 := savedNatural (columnSegment45T15360D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part31 := savedNatural (columnSegment45T15872D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part32 := savedNatural (columnSegment45T16384D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.part33 := savedNatural (columnSegment45T16896D9.data 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.assembled : AtomColumn grid45 15 0 44 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C23Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A44 : AtomColumn grid45 15 0 44 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C3Details
end SourcePackedColumn45C3Details
open SourcePackedColumn45C3Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part0 := savedNatural (columnSegment45T0D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part1 := savedNatural (columnSegment45T512D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part2 := savedNatural (columnSegment45T1024D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part3 := savedNatural (columnSegment45T1536D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part4 := savedNatural (columnSegment45T2048D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part5 := savedNatural (columnSegment45T2560D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part6 := savedNatural (columnSegment45T3072D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part7 := savedNatural (columnSegment45T3584D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part8 := savedNatural (columnSegment45T4096D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part9 := savedNatural (columnSegment45T4608D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part10 := savedNatural (columnSegment45T5120D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part11 := savedNatural (columnSegment45T5632D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part12 := savedNatural (columnSegment45T6144D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part13 := savedNatural (columnSegment45T6656D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part14 := savedNatural (columnSegment45T7168D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part15 := savedNatural (columnSegment45T7680D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part16 := savedNatural (columnSegment45T8192D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part17 := savedNatural (columnSegment45T8704D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part18 := savedNatural (columnSegment45T9216D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part19 := savedNatural (columnSegment45T9728D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part20 := savedNatural (columnSegment45T10240D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part21 := savedNatural (columnSegment45T10752D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part22 := savedNatural (columnSegment45T11264D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part23 := savedNatural (columnSegment45T11776D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part24 := savedNatural (columnSegment45T12288D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part25 := savedNatural (columnSegment45T12800D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part26 := savedNatural (columnSegment45T13312D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part27 := savedNatural (columnSegment45T13824D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part28 := savedNatural (columnSegment45T14336D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part29 := savedNatural (columnSegment45T14848D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part30 := savedNatural (columnSegment45T15360D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part31 := savedNatural (columnSegment45T15872D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part32 := savedNatural (columnSegment45T16384D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.part33 := savedNatural (columnSegment45T16896D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.assembled : AtomColumn grid45 15 0 7 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C3Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A7 : AtomColumn grid45 15 0 7 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C4Details
end SourcePackedColumn45C4Details
open SourcePackedColumn45C4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part0 := savedNatural (columnSegment45T0D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part1 := savedNatural (columnSegment45T512D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part2 := savedNatural (columnSegment45T1024D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part3 := savedNatural (columnSegment45T1536D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part4 := savedNatural (columnSegment45T2048D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part5 := savedNatural (columnSegment45T2560D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part6 := savedNatural (columnSegment45T3072D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part7 := savedNatural (columnSegment45T3584D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part8 := savedNatural (columnSegment45T4096D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part9 := savedNatural (columnSegment45T4608D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part10 := savedNatural (columnSegment45T5120D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part11 := savedNatural (columnSegment45T5632D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part12 := savedNatural (columnSegment45T6144D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part13 := savedNatural (columnSegment45T6656D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part14 := savedNatural (columnSegment45T7168D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part15 := savedNatural (columnSegment45T7680D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part16 := savedNatural (columnSegment45T8192D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part17 := savedNatural (columnSegment45T8704D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part18 := savedNatural (columnSegment45T9216D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part19 := savedNatural (columnSegment45T9728D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part20 := savedNatural (columnSegment45T10240D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part21 := savedNatural (columnSegment45T10752D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part22 := savedNatural (columnSegment45T11264D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part23 := savedNatural (columnSegment45T11776D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part24 := savedNatural (columnSegment45T12288D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part25 := savedNatural (columnSegment45T12800D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part26 := savedNatural (columnSegment45T13312D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part27 := savedNatural (columnSegment45T13824D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part28 := savedNatural (columnSegment45T14336D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part29 := savedNatural (columnSegment45T14848D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part30 := savedNatural (columnSegment45T15360D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part31 := savedNatural (columnSegment45T15872D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part32 := savedNatural (columnSegment45T16384D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.part33 := savedNatural (columnSegment45T16896D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.assembled : AtomColumn grid45 15 0 8 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C4Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A8 : AtomColumn grid45 15 0 8 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C5Details
end SourcePackedColumn45C5Details
open SourcePackedColumn45C5Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part0 := savedNatural (columnSegment45T0D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part1 := savedNatural (columnSegment45T512D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part2 := savedNatural (columnSegment45T1024D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part3 := savedNatural (columnSegment45T1536D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part4 := savedNatural (columnSegment45T2048D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part5 := savedNatural (columnSegment45T2560D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part6 := savedNatural (columnSegment45T3072D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part7 := savedNatural (columnSegment45T3584D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part8 := savedNatural (columnSegment45T4096D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part9 := savedNatural (columnSegment45T4608D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part10 := savedNatural (columnSegment45T5120D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part11 := savedNatural (columnSegment45T5632D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part12 := savedNatural (columnSegment45T6144D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part13 := savedNatural (columnSegment45T6656D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part14 := savedNatural (columnSegment45T7168D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part15 := savedNatural (columnSegment45T7680D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part16 := savedNatural (columnSegment45T8192D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part17 := savedNatural (columnSegment45T8704D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part18 := savedNatural (columnSegment45T9216D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part19 := savedNatural (columnSegment45T9728D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part20 := savedNatural (columnSegment45T10240D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part21 := savedNatural (columnSegment45T10752D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part22 := savedNatural (columnSegment45T11264D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part23 := savedNatural (columnSegment45T11776D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part24 := savedNatural (columnSegment45T12288D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part25 := savedNatural (columnSegment45T12800D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part26 := savedNatural (columnSegment45T13312D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part27 := savedNatural (columnSegment45T13824D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part28 := savedNatural (columnSegment45T14336D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part29 := savedNatural (columnSegment45T14848D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part30 := savedNatural (columnSegment45T15360D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part31 := savedNatural (columnSegment45T15872D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part32 := savedNatural (columnSegment45T16384D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.part33 := savedNatural (columnSegment45T16896D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.assembled : AtomColumn grid45 15 0 11 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C5Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A11 : AtomColumn grid45 15 0 11 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C8Details
end SourcePackedColumn45C8Details
open SourcePackedColumn45C8Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part0 := savedNatural (columnSegment45T0D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part1 := savedNatural (columnSegment45T512D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part2 := savedNatural (columnSegment45T1024D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part3 := savedNatural (columnSegment45T1536D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part4 := savedNatural (columnSegment45T2048D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part5 := savedNatural (columnSegment45T2560D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part6 := savedNatural (columnSegment45T3072D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part7 := savedNatural (columnSegment45T3584D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part8 := savedNatural (columnSegment45T4096D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part9 := savedNatural (columnSegment45T4608D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part10 := savedNatural (columnSegment45T5120D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part11 := savedNatural (columnSegment45T5632D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part12 := savedNatural (columnSegment45T6144D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part13 := savedNatural (columnSegment45T6656D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part14 := savedNatural (columnSegment45T7168D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part15 := savedNatural (columnSegment45T7680D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part16 := savedNatural (columnSegment45T8192D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part17 := savedNatural (columnSegment45T8704D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part18 := savedNatural (columnSegment45T9216D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part19 := savedNatural (columnSegment45T9728D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part20 := savedNatural (columnSegment45T10240D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part21 := savedNatural (columnSegment45T10752D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part22 := savedNatural (columnSegment45T11264D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part23 := savedNatural (columnSegment45T11776D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part24 := savedNatural (columnSegment45T12288D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part25 := savedNatural (columnSegment45T12800D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part26 := savedNatural (columnSegment45T13312D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part27 := savedNatural (columnSegment45T13824D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part28 := savedNatural (columnSegment45T14336D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part29 := savedNatural (columnSegment45T14848D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part30 := savedNatural (columnSegment45T15360D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part31 := savedNatural (columnSegment45T15872D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part32 := savedNatural (columnSegment45T16384D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.part33 := savedNatural (columnSegment45T16896D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.assembled : AtomColumn grid45 15 0 16 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C8Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A16 : AtomColumn grid45 15 0 16 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn45C9Details
end SourcePackedColumn45C9Details
open SourcePackedColumn45C9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part0 := savedNatural (columnSegment45T0D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part1 := savedNatural (columnSegment45T512D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part2 := savedNatural (columnSegment45T1024D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part3 := savedNatural (columnSegment45T1536D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part4 := savedNatural (columnSegment45T2048D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part5 := savedNatural (columnSegment45T2560D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part6 := savedNatural (columnSegment45T3072D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part7 := savedNatural (columnSegment45T3584D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part8 := savedNatural (columnSegment45T4096D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part9 := savedNatural (columnSegment45T4608D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part10 := savedNatural (columnSegment45T5120D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part11 := savedNatural (columnSegment45T5632D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part12 := savedNatural (columnSegment45T6144D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part13 := savedNatural (columnSegment45T6656D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part14 := savedNatural (columnSegment45T7168D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part15 := savedNatural (columnSegment45T7680D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part16 := savedNatural (columnSegment45T8192D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part17 := savedNatural (columnSegment45T8704D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part18 := savedNatural (columnSegment45T9216D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part19 := savedNatural (columnSegment45T9728D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part20 := savedNatural (columnSegment45T10240D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part21 := savedNatural (columnSegment45T10752D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part22 := savedNatural (columnSegment45T11264D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part23 := savedNatural (columnSegment45T11776D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part24 := savedNatural (columnSegment45T12288D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part25 := savedNatural (columnSegment45T12800D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part26 := savedNatural (columnSegment45T13312D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part27 := savedNatural (columnSegment45T13824D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part28 := savedNatural (columnSegment45T14336D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part29 := savedNatural (columnSegment45T14848D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part30 := savedNatural (columnSegment45T15360D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part31 := savedNatural (columnSegment45T15872D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part32 := savedNatural (columnSegment45T16384D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.part33 := savedNatural (columnSegment45T16896D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.assembled : AtomColumn grid45 15 0 17 :=
  assembleSegments45 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn45C9Details.numeral := savedNatural assembled.data

noncomputable def compactColumn45A17 : AtomColumn grid45 15 0 17 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources103
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources106
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources107
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources108
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources109
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources11
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources115
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources55

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def plan : GroupProduct residueMap35 where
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

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C3P80D4Details
end SourceFineClass15C3P80D4Details
open SourceFineClass15C3P80D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C3P80D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 80 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P80 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P81 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P82 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P83 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P84 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P85 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P86 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P87 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P88 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P89 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P90 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P91 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P92 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P93 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P94 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P95 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C3P80D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 80 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C4P192D4Details
end SourceFineClass15C4P192D4Details
open SourceFineClass15C4P192D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C4P192D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 192 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P192 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P193 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P194 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P195 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P196 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P197 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P198 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P199 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P200 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P201 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P202 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P203 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P204 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P205 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P206 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P207 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C4P192D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 192 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C10Details
end SourcePackedColumn35C10Details
open SourcePackedColumn35C10Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part0 := savedNatural (columnSegment35T0D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part1 := savedNatural (columnSegment35T512D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part2 := savedNatural (columnSegment35T1024D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part3 := savedNatural (columnSegment35T1536D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part4 := savedNatural (columnSegment35T2048D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part5 := savedNatural (columnSegment35T2560D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part6 := savedNatural (columnSegment35T3072D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part7 := savedNatural (columnSegment35T3584D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part8 := savedNatural (columnSegment35T4096D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part9 := savedNatural (columnSegment35T4608D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part10 := savedNatural (columnSegment35T5120D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part11 := savedNatural (columnSegment35T5632D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part12 := savedNatural (columnSegment35T6144D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part13 := savedNatural (columnSegment35T6656D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part14 := savedNatural (columnSegment35T7168D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part15 := savedNatural (columnSegment35T7680D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part16 := savedNatural (columnSegment35T8192D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part17 := savedNatural (columnSegment35T8704D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part18 := savedNatural (columnSegment35T9216D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part19 := savedNatural (columnSegment35T9728D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part20 := savedNatural (columnSegment35T10240D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part21 := savedNatural (columnSegment35T10752D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part22 := savedNatural (columnSegment35T11264D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part23 := savedNatural (columnSegment35T11776D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part24 := savedNatural (columnSegment35T12288D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part25 := savedNatural (columnSegment35T12800D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part26 := savedNatural (columnSegment35T13312D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part27 := savedNatural (columnSegment35T13824D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part28 := savedNatural (columnSegment35T14336D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part29 := savedNatural (columnSegment35T14848D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part30 := savedNatural (columnSegment35T15360D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part31 := savedNatural (columnSegment35T15872D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part32 := savedNatural (columnSegment35T16384D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.part33 := savedNatural (columnSegment35T16896D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.assembled : AtomColumn grid35 15 0 16 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C10Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A16 : AtomColumn grid35 15 0 16 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C12Details
end SourcePackedColumn35C12Details
open SourcePackedColumn35C12Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part0 := savedNatural (columnSegment35T0D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part1 := savedNatural (columnSegment35T512D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part2 := savedNatural (columnSegment35T1024D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part3 := savedNatural (columnSegment35T1536D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part4 := savedNatural (columnSegment35T2048D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part5 := savedNatural (columnSegment35T2560D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part6 := savedNatural (columnSegment35T3072D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part7 := savedNatural (columnSegment35T3584D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part8 := savedNatural (columnSegment35T4096D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part9 := savedNatural (columnSegment35T4608D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part10 := savedNatural (columnSegment35T5120D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part11 := savedNatural (columnSegment35T5632D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part12 := savedNatural (columnSegment35T6144D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part13 := savedNatural (columnSegment35T6656D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part14 := savedNatural (columnSegment35T7168D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part15 := savedNatural (columnSegment35T7680D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part16 := savedNatural (columnSegment35T8192D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part17 := savedNatural (columnSegment35T8704D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part18 := savedNatural (columnSegment35T9216D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part19 := savedNatural (columnSegment35T9728D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part20 := savedNatural (columnSegment35T10240D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part21 := savedNatural (columnSegment35T10752D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part22 := savedNatural (columnSegment35T11264D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part23 := savedNatural (columnSegment35T11776D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part24 := savedNatural (columnSegment35T12288D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part25 := savedNatural (columnSegment35T12800D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part26 := savedNatural (columnSegment35T13312D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part27 := savedNatural (columnSegment35T13824D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part28 := savedNatural (columnSegment35T14336D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part29 := savedNatural (columnSegment35T14848D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part30 := savedNatural (columnSegment35T15360D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part31 := savedNatural (columnSegment35T15872D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part32 := savedNatural (columnSegment35T16384D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.part33 := savedNatural (columnSegment35T16896D9.data 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.assembled : AtomColumn grid35 15 0 18 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C12Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A18 : AtomColumn grid35 15 0 18 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C14Details
end SourcePackedColumn35C14Details
open SourcePackedColumn35C14Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part0 := savedNatural (columnSegment35T0D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part1 := savedNatural (columnSegment35T512D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part2 := savedNatural (columnSegment35T1024D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part3 := savedNatural (columnSegment35T1536D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part4 := savedNatural (columnSegment35T2048D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part5 := savedNatural (columnSegment35T2560D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part6 := savedNatural (columnSegment35T3072D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part7 := savedNatural (columnSegment35T3584D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part8 := savedNatural (columnSegment35T4096D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part9 := savedNatural (columnSegment35T4608D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part10 := savedNatural (columnSegment35T5120D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part11 := savedNatural (columnSegment35T5632D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part12 := savedNatural (columnSegment35T6144D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part13 := savedNatural (columnSegment35T6656D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part14 := savedNatural (columnSegment35T7168D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part15 := savedNatural (columnSegment35T7680D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part16 := savedNatural (columnSegment35T8192D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part17 := savedNatural (columnSegment35T8704D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part18 := savedNatural (columnSegment35T9216D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part19 := savedNatural (columnSegment35T9728D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part20 := savedNatural (columnSegment35T10240D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part21 := savedNatural (columnSegment35T10752D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part22 := savedNatural (columnSegment35T11264D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part23 := savedNatural (columnSegment35T11776D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part24 := savedNatural (columnSegment35T12288D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part25 := savedNatural (columnSegment35T12800D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part26 := savedNatural (columnSegment35T13312D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part27 := savedNatural (columnSegment35T13824D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part28 := savedNatural (columnSegment35T14336D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part29 := savedNatural (columnSegment35T14848D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part30 := savedNatural (columnSegment35T15360D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part31 := savedNatural (columnSegment35T15872D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part32 := savedNatural (columnSegment35T16384D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.part33 := savedNatural (columnSegment35T16896D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.assembled : AtomColumn grid35 15 0 22 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C14Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A22 : AtomColumn grid35 15 0 22 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C16Details
end SourcePackedColumn35C16Details
open SourcePackedColumn35C16Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part0 := savedNatural (columnSegment35T0D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part1 := savedNatural (columnSegment35T512D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part2 := savedNatural (columnSegment35T1024D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part3 := savedNatural (columnSegment35T1536D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part4 := savedNatural (columnSegment35T2048D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part5 := savedNatural (columnSegment35T2560D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part6 := savedNatural (columnSegment35T3072D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part7 := savedNatural (columnSegment35T3584D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part8 := savedNatural (columnSegment35T4096D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part9 := savedNatural (columnSegment35T4608D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part10 := savedNatural (columnSegment35T5120D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part11 := savedNatural (columnSegment35T5632D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part12 := savedNatural (columnSegment35T6144D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part13 := savedNatural (columnSegment35T6656D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part14 := savedNatural (columnSegment35T7168D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part15 := savedNatural (columnSegment35T7680D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part16 := savedNatural (columnSegment35T8192D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part17 := savedNatural (columnSegment35T8704D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part18 := savedNatural (columnSegment35T9216D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part19 := savedNatural (columnSegment35T9728D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part20 := savedNatural (columnSegment35T10240D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part21 := savedNatural (columnSegment35T10752D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part22 := savedNatural (columnSegment35T11264D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part23 := savedNatural (columnSegment35T11776D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part24 := savedNatural (columnSegment35T12288D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part25 := savedNatural (columnSegment35T12800D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part26 := savedNatural (columnSegment35T13312D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part27 := savedNatural (columnSegment35T13824D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part28 := savedNatural (columnSegment35T14336D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part29 := savedNatural (columnSegment35T14848D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part30 := savedNatural (columnSegment35T15360D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part31 := savedNatural (columnSegment35T15872D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part32 := savedNatural (columnSegment35T16384D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.part33 := savedNatural (columnSegment35T16896D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.assembled : AtomColumn grid35 15 0 24 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C16Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A24 : AtomColumn grid35 15 0 24 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C17Details
end SourcePackedColumn35C17Details
open SourcePackedColumn35C17Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part0 := savedNatural (columnSegment35T0D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part1 := savedNatural (columnSegment35T512D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part2 := savedNatural (columnSegment35T1024D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part3 := savedNatural (columnSegment35T1536D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part4 := savedNatural (columnSegment35T2048D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part5 := savedNatural (columnSegment35T2560D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part6 := savedNatural (columnSegment35T3072D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part7 := savedNatural (columnSegment35T3584D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part8 := savedNatural (columnSegment35T4096D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part9 := savedNatural (columnSegment35T4608D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part10 := savedNatural (columnSegment35T5120D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part11 := savedNatural (columnSegment35T5632D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part12 := savedNatural (columnSegment35T6144D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part13 := savedNatural (columnSegment35T6656D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part14 := savedNatural (columnSegment35T7168D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part15 := savedNatural (columnSegment35T7680D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part16 := savedNatural (columnSegment35T8192D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part17 := savedNatural (columnSegment35T8704D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part18 := savedNatural (columnSegment35T9216D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part19 := savedNatural (columnSegment35T9728D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part20 := savedNatural (columnSegment35T10240D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part21 := savedNatural (columnSegment35T10752D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part22 := savedNatural (columnSegment35T11264D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part23 := savedNatural (columnSegment35T11776D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part24 := savedNatural (columnSegment35T12288D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part25 := savedNatural (columnSegment35T12800D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part26 := savedNatural (columnSegment35T13312D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part27 := savedNatural (columnSegment35T13824D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part28 := savedNatural (columnSegment35T14336D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part29 := savedNatural (columnSegment35T14848D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part30 := savedNatural (columnSegment35T15360D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part31 := savedNatural (columnSegment35T15872D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part32 := savedNatural (columnSegment35T16384D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.part33 := savedNatural (columnSegment35T16896D9.data 26)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.assembled : AtomColumn grid35 15 0 26 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C17Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A26 : AtomColumn grid35 15 0 26 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C20Details
end SourcePackedColumn35C20Details
open SourcePackedColumn35C20Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part0 := savedNatural (columnSegment35T0D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part1 := savedNatural (columnSegment35T512D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part2 := savedNatural (columnSegment35T1024D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part3 := savedNatural (columnSegment35T1536D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part4 := savedNatural (columnSegment35T2048D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part5 := savedNatural (columnSegment35T2560D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part6 := savedNatural (columnSegment35T3072D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part7 := savedNatural (columnSegment35T3584D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part8 := savedNatural (columnSegment35T4096D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part9 := savedNatural (columnSegment35T4608D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part10 := savedNatural (columnSegment35T5120D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part11 := savedNatural (columnSegment35T5632D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part12 := savedNatural (columnSegment35T6144D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part13 := savedNatural (columnSegment35T6656D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part14 := savedNatural (columnSegment35T7168D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part15 := savedNatural (columnSegment35T7680D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part16 := savedNatural (columnSegment35T8192D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part17 := savedNatural (columnSegment35T8704D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part18 := savedNatural (columnSegment35T9216D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part19 := savedNatural (columnSegment35T9728D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part20 := savedNatural (columnSegment35T10240D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part21 := savedNatural (columnSegment35T10752D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part22 := savedNatural (columnSegment35T11264D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part23 := savedNatural (columnSegment35T11776D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part24 := savedNatural (columnSegment35T12288D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part25 := savedNatural (columnSegment35T12800D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part26 := savedNatural (columnSegment35T13312D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part27 := savedNatural (columnSegment35T13824D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part28 := savedNatural (columnSegment35T14336D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part29 := savedNatural (columnSegment35T14848D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part30 := savedNatural (columnSegment35T15360D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part31 := savedNatural (columnSegment35T15872D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part32 := savedNatural (columnSegment35T16384D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.part33 := savedNatural (columnSegment35T16896D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.assembled : AtomColumn grid35 15 0 31 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C20Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A31 : AtomColumn grid35 15 0 31 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C22Details
end SourcePackedColumn35C22Details
open SourcePackedColumn35C22Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part0 := savedNatural (columnSegment35T0D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part1 := savedNatural (columnSegment35T512D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part2 := savedNatural (columnSegment35T1024D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part3 := savedNatural (columnSegment35T1536D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part4 := savedNatural (columnSegment35T2048D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part5 := savedNatural (columnSegment35T2560D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part6 := savedNatural (columnSegment35T3072D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part7 := savedNatural (columnSegment35T3584D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part8 := savedNatural (columnSegment35T4096D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part9 := savedNatural (columnSegment35T4608D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part10 := savedNatural (columnSegment35T5120D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part11 := savedNatural (columnSegment35T5632D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part12 := savedNatural (columnSegment35T6144D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part13 := savedNatural (columnSegment35T6656D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part14 := savedNatural (columnSegment35T7168D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part15 := savedNatural (columnSegment35T7680D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part16 := savedNatural (columnSegment35T8192D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part17 := savedNatural (columnSegment35T8704D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part18 := savedNatural (columnSegment35T9216D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part19 := savedNatural (columnSegment35T9728D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part20 := savedNatural (columnSegment35T10240D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part21 := savedNatural (columnSegment35T10752D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part22 := savedNatural (columnSegment35T11264D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part23 := savedNatural (columnSegment35T11776D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part24 := savedNatural (columnSegment35T12288D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part25 := savedNatural (columnSegment35T12800D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part26 := savedNatural (columnSegment35T13312D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part27 := savedNatural (columnSegment35T13824D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part28 := savedNatural (columnSegment35T14336D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part29 := savedNatural (columnSegment35T14848D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part30 := savedNatural (columnSegment35T15360D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part31 := savedNatural (columnSegment35T15872D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part32 := savedNatural (columnSegment35T16384D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.part33 := savedNatural (columnSegment35T16896D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.assembled : AtomColumn grid35 15 0 33 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C22Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A33 : AtomColumn grid35 15 0 33 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C4Details
end SourcePackedColumn35C4Details
open SourcePackedColumn35C4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part0 := savedNatural (columnSegment35T0D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part1 := savedNatural (columnSegment35T512D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part2 := savedNatural (columnSegment35T1024D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part3 := savedNatural (columnSegment35T1536D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part4 := savedNatural (columnSegment35T2048D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part5 := savedNatural (columnSegment35T2560D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part6 := savedNatural (columnSegment35T3072D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part7 := savedNatural (columnSegment35T3584D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part8 := savedNatural (columnSegment35T4096D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part9 := savedNatural (columnSegment35T4608D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part10 := savedNatural (columnSegment35T5120D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part11 := savedNatural (columnSegment35T5632D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part12 := savedNatural (columnSegment35T6144D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part13 := savedNatural (columnSegment35T6656D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part14 := savedNatural (columnSegment35T7168D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part15 := savedNatural (columnSegment35T7680D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part16 := savedNatural (columnSegment35T8192D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part17 := savedNatural (columnSegment35T8704D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part18 := savedNatural (columnSegment35T9216D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part19 := savedNatural (columnSegment35T9728D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part20 := savedNatural (columnSegment35T10240D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part21 := savedNatural (columnSegment35T10752D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part22 := savedNatural (columnSegment35T11264D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part23 := savedNatural (columnSegment35T11776D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part24 := savedNatural (columnSegment35T12288D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part25 := savedNatural (columnSegment35T12800D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part26 := savedNatural (columnSegment35T13312D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part27 := savedNatural (columnSegment35T13824D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part28 := savedNatural (columnSegment35T14336D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part29 := savedNatural (columnSegment35T14848D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part30 := savedNatural (columnSegment35T15360D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part31 := savedNatural (columnSegment35T15872D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part32 := savedNatural (columnSegment35T16384D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.part33 := savedNatural (columnSegment35T16896D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.assembled : AtomColumn grid35 15 0 6 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C4Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A6 : AtomColumn grid35 15 0 6 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C6Details
end SourcePackedColumn35C6Details
open SourcePackedColumn35C6Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part0 := savedNatural (columnSegment35T0D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part1 := savedNatural (columnSegment35T512D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part2 := savedNatural (columnSegment35T1024D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part3 := savedNatural (columnSegment35T1536D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part4 := savedNatural (columnSegment35T2048D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part5 := savedNatural (columnSegment35T2560D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part6 := savedNatural (columnSegment35T3072D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part7 := savedNatural (columnSegment35T3584D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part8 := savedNatural (columnSegment35T4096D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part9 := savedNatural (columnSegment35T4608D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part10 := savedNatural (columnSegment35T5120D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part11 := savedNatural (columnSegment35T5632D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part12 := savedNatural (columnSegment35T6144D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part13 := savedNatural (columnSegment35T6656D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part14 := savedNatural (columnSegment35T7168D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part15 := savedNatural (columnSegment35T7680D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part16 := savedNatural (columnSegment35T8192D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part17 := savedNatural (columnSegment35T8704D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part18 := savedNatural (columnSegment35T9216D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part19 := savedNatural (columnSegment35T9728D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part20 := savedNatural (columnSegment35T10240D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part21 := savedNatural (columnSegment35T10752D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part22 := savedNatural (columnSegment35T11264D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part23 := savedNatural (columnSegment35T11776D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part24 := savedNatural (columnSegment35T12288D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part25 := savedNatural (columnSegment35T12800D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part26 := savedNatural (columnSegment35T13312D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part27 := savedNatural (columnSegment35T13824D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part28 := savedNatural (columnSegment35T14336D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part29 := savedNatural (columnSegment35T14848D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part30 := savedNatural (columnSegment35T15360D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part31 := savedNatural (columnSegment35T15872D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part32 := savedNatural (columnSegment35T16384D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.part33 := savedNatural (columnSegment35T16896D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.assembled : AtomColumn grid35 15 0 9 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C6Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A9 : AtomColumn grid35 15 0 9 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C7Details
end SourcePackedColumn35C7Details
open SourcePackedColumn35C7Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part0 := savedNatural (columnSegment35T0D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part1 := savedNatural (columnSegment35T512D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part2 := savedNatural (columnSegment35T1024D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part3 := savedNatural (columnSegment35T1536D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part4 := savedNatural (columnSegment35T2048D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part5 := savedNatural (columnSegment35T2560D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part6 := savedNatural (columnSegment35T3072D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part7 := savedNatural (columnSegment35T3584D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part8 := savedNatural (columnSegment35T4096D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part9 := savedNatural (columnSegment35T4608D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part10 := savedNatural (columnSegment35T5120D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part11 := savedNatural (columnSegment35T5632D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part12 := savedNatural (columnSegment35T6144D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part13 := savedNatural (columnSegment35T6656D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part14 := savedNatural (columnSegment35T7168D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part15 := savedNatural (columnSegment35T7680D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part16 := savedNatural (columnSegment35T8192D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part17 := savedNatural (columnSegment35T8704D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part18 := savedNatural (columnSegment35T9216D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part19 := savedNatural (columnSegment35T9728D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part20 := savedNatural (columnSegment35T10240D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part21 := savedNatural (columnSegment35T10752D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part22 := savedNatural (columnSegment35T11264D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part23 := savedNatural (columnSegment35T11776D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part24 := savedNatural (columnSegment35T12288D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part25 := savedNatural (columnSegment35T12800D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part26 := savedNatural (columnSegment35T13312D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part27 := savedNatural (columnSegment35T13824D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part28 := savedNatural (columnSegment35T14336D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part29 := savedNatural (columnSegment35T14848D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part30 := savedNatural (columnSegment35T15360D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part31 := savedNatural (columnSegment35T15872D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part32 := savedNatural (columnSegment35T16384D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.part33 := savedNatural (columnSegment35T16896D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.assembled : AtomColumn grid35 15 0 11 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C7Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A11 : AtomColumn grid35 15 0 11 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C8Details
end SourcePackedColumn35C8Details
open SourcePackedColumn35C8Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part0 := savedNatural (columnSegment35T0D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part1 := savedNatural (columnSegment35T512D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part2 := savedNatural (columnSegment35T1024D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part3 := savedNatural (columnSegment35T1536D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part4 := savedNatural (columnSegment35T2048D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part5 := savedNatural (columnSegment35T2560D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part6 := savedNatural (columnSegment35T3072D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part7 := savedNatural (columnSegment35T3584D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part8 := savedNatural (columnSegment35T4096D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part9 := savedNatural (columnSegment35T4608D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part10 := savedNatural (columnSegment35T5120D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part11 := savedNatural (columnSegment35T5632D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part12 := savedNatural (columnSegment35T6144D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part13 := savedNatural (columnSegment35T6656D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part14 := savedNatural (columnSegment35T7168D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part15 := savedNatural (columnSegment35T7680D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part16 := savedNatural (columnSegment35T8192D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part17 := savedNatural (columnSegment35T8704D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part18 := savedNatural (columnSegment35T9216D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part19 := savedNatural (columnSegment35T9728D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part20 := savedNatural (columnSegment35T10240D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part21 := savedNatural (columnSegment35T10752D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part22 := savedNatural (columnSegment35T11264D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part23 := savedNatural (columnSegment35T11776D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part24 := savedNatural (columnSegment35T12288D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part25 := savedNatural (columnSegment35T12800D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part26 := savedNatural (columnSegment35T13312D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part27 := savedNatural (columnSegment35T13824D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part28 := savedNatural (columnSegment35T14336D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part29 := savedNatural (columnSegment35T14848D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part30 := savedNatural (columnSegment35T15360D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part31 := savedNatural (columnSegment35T15872D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part32 := savedNatural (columnSegment35T16384D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.part33 := savedNatural (columnSegment35T16896D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.assembled : AtomColumn grid35 15 0 12 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C8Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A12 : AtomColumn grid35 15 0 12 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C9Details
end SourcePackedColumn35C9Details
open SourcePackedColumn35C9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part0 := savedNatural (columnSegment35T0D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part1 := savedNatural (columnSegment35T512D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part2 := savedNatural (columnSegment35T1024D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part3 := savedNatural (columnSegment35T1536D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part4 := savedNatural (columnSegment35T2048D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part5 := savedNatural (columnSegment35T2560D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part6 := savedNatural (columnSegment35T3072D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part7 := savedNatural (columnSegment35T3584D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part8 := savedNatural (columnSegment35T4096D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part9 := savedNatural (columnSegment35T4608D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part10 := savedNatural (columnSegment35T5120D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part11 := savedNatural (columnSegment35T5632D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part12 := savedNatural (columnSegment35T6144D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part13 := savedNatural (columnSegment35T6656D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part14 := savedNatural (columnSegment35T7168D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part15 := savedNatural (columnSegment35T7680D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part16 := savedNatural (columnSegment35T8192D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part17 := savedNatural (columnSegment35T8704D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part18 := savedNatural (columnSegment35T9216D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part19 := savedNatural (columnSegment35T9728D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part20 := savedNatural (columnSegment35T10240D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part21 := savedNatural (columnSegment35T10752D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part22 := savedNatural (columnSegment35T11264D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part23 := savedNatural (columnSegment35T11776D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part24 := savedNatural (columnSegment35T12288D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part25 := savedNatural (columnSegment35T12800D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part26 := savedNatural (columnSegment35T13312D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part27 := savedNatural (columnSegment35T13824D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part28 := savedNatural (columnSegment35T14336D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part29 := savedNatural (columnSegment35T14848D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part30 := savedNatural (columnSegment35T15360D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part31 := savedNatural (columnSegment35T15872D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part32 := savedNatural (columnSegment35T16384D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.part33 := savedNatural (columnSegment35T16896D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.assembled : AtomColumn grid35 15 0 13 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C9Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A13 : AtomColumn grid35 15 0 13 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density35Certificate : PLift (ErrorBound 35 LogShort.wheel (796262400/131710070791) (57513920/323323)) :=
  ⟨by
  have origin : ShiftLimits 35 277134 69120 1233888 1303008 53919300 205871 (prefixStage277134.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage277134 profile277134 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density35 : ErrorBound 35 LogShort.wheel (796262400/131710070791) (57513920/323323) := wheel_density35Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourceSortedRow35D1Details
end SourceSortedRow35D1Details
open SourceSortedRow35D1Details

private noncomputable def SourceSortedRow35D1Details.columns : (a : ℕ) → Option (AtomColumn grid35 15 0 a)
  | 1 => some compactColumn35A1
  | 2 => some compactColumn35A2
  | 3 => some compactColumn35A3
  | 4 => some compactColumn35A4
  | 6 => some compactColumn35A6
  | 8 => some compactColumn35A8
  | 9 => some compactColumn35A9
  | 11 => some compactColumn35A11
  | 12 => some compactColumn35A12
  | 13 => some compactColumn35A13
  | 16 => some compactColumn35A16
  | 17 => some compactColumn35A17
  | 18 => some compactColumn35A18
  | 19 => some compactColumn35A19
  | 22 => some compactColumn35A22
  | 23 => some compactColumn35A23
  | 24 => some compactColumn35A24
  | 26 => some compactColumn35A26
  | 27 => some compactColumn35A27
  | 29 => some compactColumn35A29
  | 31 => some compactColumn35A31
  | 32 => some compactColumn35A32
  | 33 => some compactColumn35A33
  | 34 => some compactColumn35A34
  | _ => none

noncomputable def row35_1 : GridRow grid35 1 :=
  initialFromSource grid35 (sourceFromColumns columnSegment35T0D15 columns) (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceUniformTable35Details
end SourceUniformTable35Details
open SourceUniformTable35Details

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceUniformTable35Details.uniformBounds35 : UniformTable 35 wheelStage35.count density35 178 :=
  UniformTable.ofBounds Bucket35.coefficient Bucket35.offsetLow Bucket35.offsetHigh
    Bucket35.lookup (by decide +kernel) (by decide +kernel)

def uniformTable35 : UniformTable 35 wheelStage35.count density35 178 where
  slope := rawSlope Bucket35.coefficient
  low k := ⌊Bucket35.offsetLow k⌋
  high k := ⌈Bucket35.offsetHigh k⌉
  lookup := uniformBounds35.lookup
  leading := uniformBounds35.leading

theorem uniform_density35 : Density.ErrorBound 35 LogShort.wheel (density35:ℝ) ((57513920/323323:ℚ):ℝ) := by
  convert wheel_density35 using 2 <;> norm_num [density35]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint35D2 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic35.plan (26*gridSpan grid35 2) t row35_1.data row35_1.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def parameters35 : IntegerParameters := ⟨0x4005931019f8400593100f676c7a0000a605b4c040058977b75c40058977ac9e6bc80000a66b706740057fdfe48740057fdfd8476b160000a6d1c9bd40057648d07640057648c3e36a640000a738f84f40056cb24cca40056cb2416169b20000a7a0c91a4005631c5bc14005631c4e8369000000a8093e1d40055986cb3c40055986bea3684e0000a87221be40054ff2926340054ff28653679c0000a8dc8fd54005465ef0634005465ee29966ea0000a947aa8c40053ccbe39c40053ccbd53066380000a9b37417400533393bfc400533392ceb65860000aa1fb36d400529a75e18400529a74fc864d40000aa8ce16640052016808b40052016719564220000aafb3f8140051686709a4005168662d463700000ab6a95ba40050cf6c8e840050cf6bb2262be0000abda69a6400503692fab40050369221b620c0000ac4cc3114004f9dc01984004f9dbf2bf615a0000acbfa1194004f04f08524004f04ef90b60a80000ad32c1e24004e6c27bb14004e6c26ace5ff60000ada669174004dd37697b4004dd375a345f440000ae1bf09b4004d3acc5a14004d3acb71a5e920000ae9204394004ca2258124004ca224a685de00000af085e624004c09859f84004c0984cd55d2e0000af7f469f4004b70fe2904004b70fd51a5c7c0000aff82ace4004ad8886884004ad88792e5bca0000b072844e4004a40162b04004a40156685b180000b0ed298d40049a7ab1fc40049a7aa5d05a660000b1686766400490f439e2400490f42f3659b40000b1e3f21a4004876ee3af4004876ed8a159020000b26102c740047de9c80440047de9bda458500000b2de629a400474660d55400474660308579e0000b35da5ae40046ae37c9540046ae3729a56ec0000b3de86b8400461629399400461628932563a0000b461bd4f400457e22635400457e21ad855880000b4e5a29e40044e62af9340044e62a3ab54d60000b56aeae3400444e3b4fd400444e3a97c54240000b5f0e77240043b6576e140043b656b6f53720000b677f60b400431e834e3400431e828ce52c00000b70078ea4004286b72c14004286b670a520e0000b789b8f140041eef718e40041eef6543515c0000b814189340041574312240041574259550aa0000b89f9c9040040bf9f6f940040bf9ead04ff80000b92cadf340040281069d40040280fc284f460000b9bbbcb04003f90922814003f909190e4e940000ba4c6d614003ef9292504003ef9288694de20000badf361d4003e61d156a4003e61d0a584d300000bb73b6fc4003dca867f34003dca85de34c7e0000bc0988ca4003d33446e54003d3343ce24bcc0000bca03e8c4003c9c1cf164003c9c1c4a94b1a0000bd39b0bb4003c04f9f7a4003c04f93e24a680000bdd39a224003b6de46294003b6de3c0b49b60000be6eed914003ad6dc7154003ad6dbcb949040000bf0bb1c14003a3fddb2b4003a3fdd13c48520000bfa96f9840039a8e389540039a8e2dd447a00000c047ab6e4003912009744003911fff7146ee0000c0e8693b400387b39f2e400387b395a4463c0000c18c44c440037e47821640037e4778e6458a0000c230a846400374dbfee1400374dbf4a044d80000c2d61e6340036b7163b340036b7158e144260000c37d373240036207b30240036207a7fa43740000c425fb104003589e50e34003589e463742c20000c4cf4f2f40034f35dc7240034f35d21842100000c57a59e7400345ce5829400345ce4db4415e0000c627242f40033c686a4940033c685e7540ac0000c6d6ed1740033303726c4003330365f53ffa0000c7888edd4003299eccfe4003299ec1463f480000c83ad0794003203b228b4003203b16823e960000c8eef868400316d87446400316d86a093de40000c9a5112540030d77738640030d7769133d320000ca5e7e1c4003041776ed400304176c0e3c800000cb19f9894002faba98e54002faba8e573bce0000cbdbe8cf4002f15e15084002f15e0b3d3b1c0000cc9e96aa4002e803b73e4002e803ae2a3a6a0000cd65db7b4002deaa72394002deaa699139b80000ce2f80cd4002d551e8e94002d551e0fd39060000cefac3eb4002cbfadde64002cbfad6d238540000cfc956dc4002c2a493394002c2a48d8937a20000d0999c284002b94fcfe84002b94fcb2c36f00000d16d5bee4002affd646d4002affd5f35363e0000d2468c9f4002a6abc4714002a6abbea5358c0000d3219dab40029d5a8a5240029d5a83c534da0000d3fda2044002940a1e804002940a16b134280000d4db935a40028abb540f40028abb4b3333760000d5bd79074002816dc5d94002816dbe7532c40000d6a26df2400278210e2240027821074432120000d78978ed40026ed59bbe40026ed5949231600000d873b77e4002658a97a04002658a8f9c30ae0000d95f0c5440025c41bd9340025c41b50b2ffc0000da4ff828400252f953fa400252f94aed2f4a0000db420a61400249b323e4400249b31bfb2e980000dc3a07c54002406ec5fd4002406ebeb62de60000dd36f7b34002372b557a4002372b4dc12d340000de36740a40022de9c57540022de9be2e2c820000df3b3175400224a9a3ec400224a99dfe2bd00000e044048f40021b6a7ba540021b6a747f2b1e0000e14fa32d4002122ccb574002122cc42b2a6c0000e25f8fd7400208f09a62400208f0933729ba0000e373ee964001ffb6726c4001ffb66b0a29080000e48e75f34001f67dd8964001f67dd04528560000e5adcaad4001ed464be04001ed46432527a40000e6d06a754001e40f46ae4001e40f3e7726f20000e7f4b70e4001dadaf2e74001dadaec0a26400000e921b0164001d1a847794001d1a84156258e0000ea541dc74001c879995a4001c879927d24dc0000eb9413f24001bf4c177e4001bf4c1075242a0000ecd820e44001b61f2c374001b61f25ff23780000ee1e43524001acf372f64001acf36cc222c60000ef68a5934001a3cc07244001a3cc01c522140000f0c2d11c40019aa7d11640019aa7caaa21620000f22938134001918441d8400191843bf320b00000f3922c134001886204d940018861ff161ffe0000f500566e40017f41cd0d40017f41c75b1f4c0000f6769c2b400176224385400176223e5d1e9a0000f7efaa4740016d04ceae40016d04cae51de80000f9715282400163e97c10400163e977471d360000fafbfbac40015ad0563540015ad052261c840000fc9013f9400151baf170400151baecad1bd20000fe34f0bc400148a65122400148a64c2a1b200000ffdd531840013f9408be40013f94045e1a6e00010190a31c400136835a1640013683549b19bc0001034b8dad40012d737a6640012d7374d2190a0001050a5f3f400124653f5d4001246538431858000106d1349240011b5c1dad40011b5c169417a6000108b1e7ed4001125862dc400112585c7816f400010aaf97f140010955962d400109559035164200010cb274a240010054adba40010054a774159000010ebffd064000f754bc4c4000f754b56914de000110d3062d4000ee59c0684000ee59ba56142c00011303661b4000e55fcb904000e55fc4f1137a0001153a08e64000dc68fb204000dc68f47212c80001178452a24000d3756c434000d37565481216000119e3accf4000ca841a074000ca8412d4116400011c51ee804000c1963dfb4000c196361310b200011ed7f8014000b8abf9544000b8abf26e100000012177ad1d4000afc2ef274000afc2e9430f4e00012420665f4000a6e04e1a4000a6e048500e9c000126fa18b440009dff029d40009dfefdf90dea000129de721240009521d9d040009521d5790d3800012ce4b42d40008c478dd540008c4787e50c8600013003591f4000837806a24000837801ca0bd400013384f08440007aabd41f40007aabcdca0b22000137277854400071e15627400071e150840a7000013adb64c64000691a5bd64000691a566509be00013eb4213d400060553048400060552b33090c000142a05da240005793bf5140005793b9be085a000146b6037140004eda3e8e40004eda397907a800014b29a6e6400046272ebf4000462729b106f600014fefac8940003d78ac9640003d78a7a10644000154f3920d400034d1745d400034d16fcd059200015a60fe2840002c2ccc2c40002c2cc74104e000015ff58dc24000238d7d414000238d7844042e000165df66e340001af6d5ac40001af6d10d037c00016c5e273640001263414d400012633d9702ca0001731544d6400009d9921d400009d98ede021800017a8f00604000015af8234000015af57d0166000182fd0a543ffff8e491e03ffff8e4907d00b300018c33d3b74000000000013fffffffffff00b3000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def parameters35_correctCertificate : PLift (parameters35.Agrees uniformTable35.slope uniformTable35.budget uniformTable35.offset) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem parameters35_correct : parameters35.Agrees uniformTable35.slope uniformTable35.budget uniformTable35.offset := parameters35_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T0 := savedNatural (cyclotomicPoint35D2 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T1 := savedNatural (cyclotomicPoint35D2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T2 := savedNatural (cyclotomicPoint35D2 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T12 := savedNatural (cyclotomicPoint35D2 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T13 := savedNatural (cyclotomicPoint35D2 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T14 := savedNatural (cyclotomicPoint35D2 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T15 := savedNatural (cyclotomicPoint35D2 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T16 := savedNatural (cyclotomicPoint35D2 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T17 := savedNatural (cyclotomicPoint35D2 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T18 := savedNatural (cyclotomicPoint35D2 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T19 := savedNatural (cyclotomicPoint35D2 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T20 := savedNatural (cyclotomicPoint35D2 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T21 := savedNatural (cyclotomicPoint35D2 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T22 := savedNatural (cyclotomicPoint35D2 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T23 := savedNatural (cyclotomicPoint35D2 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T24 := savedNatural (cyclotomicPoint35D2 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T25 := savedNatural (cyclotomicPoint35D2 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T26 := savedNatural (cyclotomicPoint35D2 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T27 := savedNatural (cyclotomicPoint35D2 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T28 := savedNatural (cyclotomicPoint35D2 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T29 := savedNatural (cyclotomicPoint35D2 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T3 := savedNatural (cyclotomicPoint35D2 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T4 := savedNatural (cyclotomicPoint35D2 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T5 := savedNatural (cyclotomicPoint35D2 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T30 := savedNatural (cyclotomicPoint35D2 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T31 := savedNatural (cyclotomicPoint35D2 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T32 := savedNatural (cyclotomicPoint35D2 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T33 := savedNatural (cyclotomicPoint35D2 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T34 := savedNatural (cyclotomicPoint35D2 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T35 := savedNatural (cyclotomicPoint35D2 35)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T6 := savedNatural (cyclotomicPoint35D2 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T7 := savedNatural (cyclotomicPoint35D2 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T8 := savedNatural (cyclotomicPoint35D2 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T9 := savedNatural (cyclotomicPoint35D2 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T10 := savedNatural (cyclotomicPoint35D2 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue35D2T11 := savedNatural (cyclotomicPoint35D2 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec35 : RegionSpec 262144 where
  layout := bandLayout262144
  width := 104
  phi := 24
  error := 178
  parameters := parameters35
  slope := uniformTable35.slope
  budget := uniformTable35.budget
  offset := uniformTable35.offset
  agrees := parameters35_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples35D2 : ℕ → ℕ
  | 0 => cyclotomicValue35D2T0.val
  | 1 => cyclotomicValue35D2T1.val
  | 2 => cyclotomicValue35D2T2.val
  | 3 => cyclotomicValue35D2T3.val
  | 4 => cyclotomicValue35D2T4.val
  | 5 => cyclotomicValue35D2T5.val
  | 6 => cyclotomicValue35D2T6.val
  | 7 => cyclotomicValue35D2T7.val
  | 8 => cyclotomicValue35D2T8.val
  | 9 => cyclotomicValue35D2T9.val
  | 10 => cyclotomicValue35D2T10.val
  | 11 => cyclotomicValue35D2T11.val
  | 12 => cyclotomicValue35D2T12.val
  | 13 => cyclotomicValue35D2T13.val
  | 14 => cyclotomicValue35D2T14.val
  | 15 => cyclotomicValue35D2T15.val
  | 16 => cyclotomicValue35D2T16.val
  | 17 => cyclotomicValue35D2T17.val
  | 18 => cyclotomicValue35D2T18.val
  | 19 => cyclotomicValue35D2T19.val
  | 20 => cyclotomicValue35D2T20.val
  | 21 => cyclotomicValue35D2T21.val
  | 22 => cyclotomicValue35D2T22.val
  | 23 => cyclotomicValue35D2T23.val
  | 24 => cyclotomicValue35D2T24.val
  | 25 => cyclotomicValue35D2T25.val
  | 26 => cyclotomicValue35D2T26.val
  | 27 => cyclotomicValue35D2T27.val
  | 28 => cyclotomicValue35D2T28.val
  | 29 => cyclotomicValue35D2T29.val
  | 30 => cyclotomicValue35D2T30.val
  | 31 => cyclotomicValue35D2T31.val
  | 32 => cyclotomicValue35D2T32.val
  | 33 => cyclotomicValue35D2T33.val
  | 34 => cyclotomicValue35D2T34.val
  | 35 => cyclotomicValue35D2T35.val
  | _ => 0

private theorem storedPoints35D2 : ∀ t : Fin 36, cyclotomicSamples35D2 t.val = cyclotomicPoint35D2 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue35D2T0.property
    | ⟨1, _⟩ => cyclotomicValue35D2T1.property
    | ⟨2, _⟩ => cyclotomicValue35D2T2.property
    | ⟨3, _⟩ => cyclotomicValue35D2T3.property
    | ⟨4, _⟩ => cyclotomicValue35D2T4.property
    | ⟨5, _⟩ => cyclotomicValue35D2T5.property
    | ⟨6, _⟩ => cyclotomicValue35D2T6.property
    | ⟨7, _⟩ => cyclotomicValue35D2T7.property
    | ⟨8, _⟩ => cyclotomicValue35D2T8.property
    | ⟨9, _⟩ => cyclotomicValue35D2T9.property
    | ⟨10, _⟩ => cyclotomicValue35D2T10.property
    | ⟨11, _⟩ => cyclotomicValue35D2T11.property
    | ⟨12, _⟩ => cyclotomicValue35D2T12.property
    | ⟨13, _⟩ => cyclotomicValue35D2T13.property
    | ⟨14, _⟩ => cyclotomicValue35D2T14.property
    | ⟨15, _⟩ => cyclotomicValue35D2T15.property
    | ⟨16, _⟩ => cyclotomicValue35D2T16.property
    | ⟨17, _⟩ => cyclotomicValue35D2T17.property
    | ⟨18, _⟩ => cyclotomicValue35D2T18.property
    | ⟨19, _⟩ => cyclotomicValue35D2T19.property
    | ⟨20, _⟩ => cyclotomicValue35D2T20.property
    | ⟨21, _⟩ => cyclotomicValue35D2T21.property
    | ⟨22, _⟩ => cyclotomicValue35D2T22.property
    | ⟨23, _⟩ => cyclotomicValue35D2T23.property
    | ⟨24, _⟩ => cyclotomicValue35D2T24.property
    | ⟨25, _⟩ => cyclotomicValue35D2T25.property
    | ⟨26, _⟩ => cyclotomicValue35D2T26.property
    | ⟨27, _⟩ => cyclotomicValue35D2T27.property
    | ⟨28, _⟩ => cyclotomicValue35D2T28.property
    | ⟨29, _⟩ => cyclotomicValue35D2T29.property
    | ⟨30, _⟩ => cyclotomicValue35D2T30.property
    | ⟨31, _⟩ => cyclotomicValue35D2T31.property
    | ⟨32, _⟩ => cyclotomicValue35D2T32.property
    | ⟨33, _⟩ => cyclotomicValue35D2T33.property
    | ⟨34, _⟩ => cyclotomicValue35D2T34.property
    | ⟨35, _⟩ => cyclotomicValue35D2T35.property
    | ⟨k+36, hk⟩ => False.elim (by change k+36 < 36 at hk; omega)

noncomputable def cyclotomicProduct35D2 : GridRow grid35 2 :=
  GroupProduct.signedRow (grid:=grid35) (a:=1) (b:=1) Cyclotomic35.plan row35_1 row35_1 true (fun _ => rfl) cyclotomicSamples35D2 (fun t ht => storedPoints35D2 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry35P0S2 : regionSpec35.fullGeometry 0 2 :=
  geo262144_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry35P1S2 : regionSpec35.fullGeometry 1 2 :=
  geo262144_1_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry35P2S2 : regionSpec35.fullGeometry 2 2 :=
  geo262144_2_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry35P3S0 : regionSpec35.fullGeometry 3 0 :=
  geo262144_3_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry35P3S2 : regionSpec35.fullGeometry 3 2 :=
  geo262144_3_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock35P1S2G1Details
end SourceIntervalBlock35P1S2G1Details
open SourceIntervalBlock35P1S2G1Details

private noncomputable def SourceIntervalBlock35P1S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec35.evaluateLocal 1 2 u regionGeometry35P1S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock35P1S2G1False : TargetPiece regionSpec35.width (regionSpec35.cell 1 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock35P1S2G1True : TargetPiece regionSpec35.width (regionSpec35.cell 1 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock35P1S2G2Details
end SourceIntervalBlock35P1S2G2Details
open SourceIntervalBlock35P1S2G2Details

private noncomputable def SourceIntervalBlock35P1S2G2Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec35.evaluateLocal 1 2 u regionGeometry35P1S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partFalse0 := (block false 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partFalse1 := (block false 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partFalse2 := (block false 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partFalse3 := (block false 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partFalse4 := (block false 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partFalse5 := (block false 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partFalse6 := (block false 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partFalse7 := (block false 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock35P1S2G2False : TargetPiece regionSpec35.width (regionSpec35.cell 1 2 false) 65536 19776 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partTrue0 := (block true 65536 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partTrue1 := (block true 69632 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partTrue2 := (block true 73728 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partTrue3 := (block true 77824 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partTrue4 := (block true 81920 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partTrue5 := (block true 83968 10 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partTrue6 := (block true 84992 8 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P1S2G2Details.partTrue7 := (block true 85248 6 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock35P1S2G2True : TargetPiece regionSpec35.width (regionSpec35.cell 1 2 true) 65536 19776 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock35P2S2G0Details
end SourceIntervalBlock35P2S2G0Details
open SourceIntervalBlock35P2S2G0Details

private noncomputable def SourceIntervalBlock35P2S2G0Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec35.evaluateLocal 2 2 u regionGeometry35P2S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partFalse0 := (block false 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partFalse1 := (block false 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partFalse2 := (block false 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partFalse3 := (block false 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partFalse4 := (block false 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partFalse5 := (block false 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partFalse6 := (block false 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partFalse7 := (block false 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock35P2S2G0False : TargetPiece regionSpec35.width (regionSpec35.cell 2 2 false) 0 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partTrue0 := (block true 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partTrue1 := (block true 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partTrue2 := (block true 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partTrue3 := (block true 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partTrue4 := (block true 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partTrue5 := (block true 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partTrue6 := (block true 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock35P2S2G0Details.partTrue7 := (block true 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock35P2S2G0True : TargetPiece regionSpec35.width (regionSpec35.cell 2 2 true) 0 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

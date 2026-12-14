import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources119
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.BinTransfer

structure AtomColumn {R : ℕ+} {q : ℕ} (g : Grid R q) (d t a : ℕ) where
  data : ℕ
  correct : data=packed 26 (256*2^d) (fun i => count q (10^9) (logBin R) 1 a (blockBase g t+i))

def columnOfSource {R : ℕ+} {q d t a : ℕ} {g : Grid R q} (s : AtomSource g d t)
    (ha : a < q) (v : {x : ℕ // x=s.data a}) : AtomColumn g d t a :=
  ⟨v.val,v.property.trans (s.exactData a ha)⟩

def combineColumns {R : ℕ+} {q d t a : ℕ} {g : Grid R q} (l : AtomColumn g d t a)
    (r : AtomColumn g d (t+2^d) a) : AtomColumn g (d+1) t a where
  data := l.data+(r.data <<< (26*(256*2^d)))
  correct := by
    let n := 256*2^d
    let f i := count q (10^9) (logBin R) 1 a (blockBase g t+i)
    have right : r.data=packed 26 n (fun i => f (n+i)) := by
      rw [r.correct]; apply pack_congr; intro i _
      have idx : blockBase g (t+2^d)+i=blockBase g t+(n+i) := by unfold blockBase n; ring
      simp only [f,idx]
    have left : l.data=packed 26 n f := l.correct
    have size : 256*2^(d+1)=n+n := by unfold n; rw [pow_succ]; ring
    change l.data+(r.data <<< (26*n))=packed 26 (256*2^(d+1)) f
    rw [left,right,size,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm (packed 26 n (fun i => f (n+i)))]
    exact (Packing.split (2^26) n n f).symm

noncomputable def emptyColumn {R : ℕ+} {q d t a : ℕ} (g : Grid R q) (ha : a < q)
    (late : g.cap < blockBase g t) : AtomColumn g d t a :=
  columnOfSource (sourceEmpty g late) ha ⟨0,rfl⟩

def memoColumn {R : ℕ+} {q d t a : ℕ} {g : Grid R q} (c : AtomColumn g d t a)
    (v : {x : ℕ // x=c.data}) : AtomColumn g d t a := ⟨v.val,v.property.trans c.correct⟩

def sourceFromColumns {R : ℕ+} {q d t : ℕ} {g : Grid R q} (fallback : AtomSource g d t)
    (columns : (a : ℕ) → Option (AtomColumn g d t a)) : AtomSource g d t where
  data a := match columns a with | some c => c.data | none => fallback.data a
  exactData a ha := by
    cases h : columns a with
    | none => exact fallback.exactData a ha
    | some c => exact c.correct

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P2S2G19 : TargetPiece 96 (edgeSequence bandLayout1048576 2 2) 311296 16384 :=
  (compactConsecutiveSlice bandLayout1048576 2 2 311296 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1761
    | 1 => savedPage _ _ _ fourValue1048576D12J1762
    | 2 => savedPage _ _ _ fourValue1048576D12J1763
    | 3 => savedPage _ _ _ fourValue1048576D12J1764
    | 4 => savedPage _ _ _ fourValue1048576D12J1765
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P3S2G15 : TargetPiece 96 (edgeSequence bandLayout1048576 3 2) 245760 16384 :=
  (compactConsecutiveSlice bandLayout1048576 3 2 245760 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1745
    | 1 => savedPage _ _ _ fourValue1048576D12J1746
    | 2 => savedPage _ _ _ fourValue1048576D12J1747
    | 3 => savedPage _ _ _ fourValue1048576D12J1748
    | 4 => savedPage _ _ _ fourValue1048576D12J1749
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem profile1939938 : Bounds 1939938 414720 13080222 13494942 :=
  test_sound (ps:=[2, 3, 7, 11, 13, 17, 19]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

def prefixStage1939938 : CountStage 2 1939938 := by
  let first : CountStage 2 2 := ⟨rank0 2,initial (by decide)⟩
  let at3 := first.sift 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at7 := at3.sift 7 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at11 := at7.sift 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at13 := at11.sift 13 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at17 := at13.sift 17 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at19 := at17.sift 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact at19

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem profile3233230 : Bounds 3233230 829440 23848670 24678110 :=
  test_sound (ps:=[2, 5, 7, 11, 13, 17, 19]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

def prefixStage3233230 : CountStage 2 3233230 := by
  let first : CountStage 2 2 := ⟨rank0 2,initial (by decide)⟩
  let at5 := first.sift 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at7 := at5.sift 7 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at11 := at7.sift 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at13 := at11.sift 13 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at17 := at13.sift 17 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at19 := at17.sift 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact at19

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem profile461890 : Bounds 461890 138240 2287500 2425740 :=
  test_sound (ps:=[2, 5, 11, 13, 17, 19]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

def prefixStage461890 : CountStage 2 461890 := by
  let first : CountStage 2 2 := ⟨rank0 2,initial (by decide)⟩
  let at5 := first.sift 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at11 := at5.sift 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at13 := at11.sift 13 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at17 := at13.sift 17 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at19 := at17.sift 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact at19

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def residueMap35 : ResidueTable 35 :=
  ⟨24,0x2221201f1d1b1a181716131211100d0c0b09080604030201,0x17161514ff13ff1211ff100f0effff0d0c0b0affff090807ff0605ff04ff03020100ff,0xc0806040e030a02120716011005150d140913110f0b170100100c08060515040d0e1403090a130212110f0b071716020d00120c14080906071613040110110e0f030b05170a1503010900100c0a13080206120511150f040d0b07170e16140402010d001210110c0e140f0803090b060705170a161513050311010900150f10040c0d0a0b13070802170e16061412060e02070d0f00031216130b0c0401051417080a10150911070f121314150600160b0a090e0d0c01171102030405081008040302010d090b00061207100511170c0e0a161514130f09100a0805040b160300020611151714010c13120f0d070e0a050b03110113070908000215170f0e10041606140c120d0b111309151016120a030800170f140d050107020e04060c0c06040e020701050d140f170008030a121610150913110b0d120c14061604100e0f17150200080907130111030b050a0e070d0f12130c011417151106020003160b0405080a10090f131415160a0e0c17110510071206000b090d01020304081008050403021117010c0d0e090a0b160006151413120f07110915100a0817140501040c0b13161203000f0d07020e06121406160e17020807130b0a0d0c04100f150009011103051315160a170507060b0903080f140e0c111012000d01020414160e17070b0d040f15110512060208130a0c1000090103150a17050b030f0e11100104131607060908140c12000d021617070b0f111202130a0903140e0d04150506080c100001170b0f111309140d15051001160712020a030e0406080c00,by decide,by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def residueMap35_validCertificate : PLift (residueMap35.Valid) :=
  ⟨by
  apply residueMap35.valid_of_checked
  unfold ResidueTable.Checked
  decide +kernel⟩

theorem residueMap35_valid : residueMap35.Valid := residueMap35_validCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Rank

namespace SourceWheelRank35Details
end SourceWheelRank35Details
open SourceWheelRank35Details

private abbrev SourceWheelRank35Details.smallPrimes : List ℕ := [2, 3, 11, 13]

set_option maxRecDepth 20000 in
private noncomputable def SourceWheelRank35Details.table : {t : ℕ // t = prefixTable 14 858 smallPrimes} := by
  refine ⟨?data,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 20000 in
noncomputable def wheelStage35 : CountStage 35 304250263527210 := by
  let s0 := periodicStage 35 858 809 table.val smallPrimes table.property
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  let s1 := s0.sift 17 33 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s2 := s1.sift 19 24 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s3 := s2.sift 23 32 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s4 := s3.sift 29 29 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s5 := s4.sift 31 26 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s6 := s5.sift 37 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s7 := s6.sift 41 6 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s7

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid35 := referenceWith (r:=25) residueMap35 residueMap35_valid (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

abbrev density35 : ℚ := 44144787456000/(304250263527210*24)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T0 : AtomSource grid35 6 0 :=
  storeProjection grid35 CommonBands.hb0k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 0 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T64 : AtomSource grid35 6 64 :=
  storeProjection grid35 CommonBands.hb128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 64 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T128 : AtomSource grid35 6 128 :=
  storeProjection grid35 CommonBands.hb256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T192 : AtomSource grid35 6 192 :=
  storeProjection grid35 CommonBands.hb384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T256 : AtomSource grid35 6 256 :=
  storeProjection grid35 CommonBands.hb512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T320 : AtomSource grid35 6 320 :=
  storeProjection grid35 CommonBands.hb640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T384 : AtomSource grid35 6 384 :=
  storeProjection grid35 CommonBands.hb768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T448 : AtomSource grid35 6 448 :=
  storeProjection grid35 CommonBands.hb896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 448 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T512 : AtomSource grid35 6 512 :=
  storeProjection grid35 CommonBands.hb1024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T576 : AtomSource grid35 6 576 :=
  storeProjection grid35 CommonBands.hb1152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T640 : AtomSource grid35 6 640 :=
  storeProjection grid35 CommonBands.hb1280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T704 : AtomSource grid35 6 704 :=
  storeProjection grid35 CommonBands.hb1408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T768 : AtomSource grid35 6 768 :=
  storeProjection grid35 CommonBands.hb1536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T832 : AtomSource grid35 6 832 :=
  storeProjection grid35 CommonBands.hb1664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T896 : AtomSource grid35 6 896 :=
  storeProjection grid35 CommonBands.hb1792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T960 : AtomSource grid35 6 960 :=
  storeProjection grid35 CommonBands.hb1920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5120 : AtomSource grid35 6 5120 :=
  storeProjection grid35 CommonBands.hb10240k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5184 : AtomSource grid35 6 5184 :=
  storeProjection grid35 CommonBands.hb10368k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5248 : AtomSource grid35 6 5248 :=
  storeProjection grid35 CommonBands.hb10496k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5312 : AtomSource grid35 6 5312 :=
  storeProjection grid35 CommonBands.hb10624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5376 : AtomSource grid35 6 5376 :=
  storeProjection grid35 CommonBands.hb10752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5440 : AtomSource grid35 6 5440 :=
  storeProjection grid35 CommonBands.hb10880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5504 : AtomSource grid35 6 5504 :=
  storeProjection grid35 CommonBands.hb11008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5568 : AtomSource grid35 6 5568 :=
  storeProjection grid35 CommonBands.hb11136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5568 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5632 : AtomSource grid35 6 5632 :=
  storeProjection grid35 CommonBands.hb11264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5696 : AtomSource grid35 6 5696 :=
  storeProjection grid35 CommonBands.hb11392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5760 : AtomSource grid35 6 5760 :=
  storeProjection grid35 CommonBands.hb11520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5760 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5824 : AtomSource grid35 6 5824 :=
  storeProjection grid35 CommonBands.hb11648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5888 : AtomSource grid35 6 5888 :=
  storeProjection grid35 CommonBands.hb11776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5952 : AtomSource grid35 6 5952 :=
  storeProjection grid35 CommonBands.hb11904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6016 : AtomSource grid35 6 6016 :=
  storeProjection grid35 CommonBands.hb12032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6080 : AtomSource grid35 6 6080 :=
  storeProjection grid35 CommonBands.hb12160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6080 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6144 : AtomSource grid35 6 6144 :=
  storeProjection grid35 CommonBands.hb12288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6208 : AtomSource grid35 6 6208 :=
  storeProjection grid35 CommonBands.hb12416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6272 : AtomSource grid35 6 6272 :=
  storeProjection grid35 CommonBands.hb12544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6336 : AtomSource grid35 6 6336 :=
  storeProjection grid35 CommonBands.hb12672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6400 : AtomSource grid35 6 6400 :=
  storeProjection grid35 CommonBands.hb12800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6464 : AtomSource grid35 6 6464 :=
  storeProjection grid35 CommonBands.hb12928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6528 : AtomSource grid35 6 6528 :=
  storeProjection grid35 CommonBands.hb13056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6592 : AtomSource grid35 6 6592 :=
  storeProjection grid35 CommonBands.hb13184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6592 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6656 : AtomSource grid35 6 6656 :=
  storeProjection grid35 CommonBands.hb13312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6720 : AtomSource grid35 6 6720 :=
  storeProjection grid35 CommonBands.hb13440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6784 : AtomSource grid35 6 6784 :=
  storeProjection grid35 CommonBands.hb13568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6784 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6848 : AtomSource grid35 6 6848 :=
  storeProjection grid35 CommonBands.hb13696k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6912 : AtomSource grid35 6 6912 :=
  storeProjection grid35 CommonBands.hb13824k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T6976 : AtomSource grid35 6 6976 :=
  storeProjection grid35 CommonBands.hb13952k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7040 : AtomSource grid35 6 7040 :=
  storeProjection grid35 CommonBands.hb14080k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7104 : AtomSource grid35 6 7104 :=
  storeProjection grid35 CommonBands.hb14208k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7104 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7168 : AtomSource grid35 6 7168 :=
  storeProjection grid35 CommonBands.hb14336k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7232 : AtomSource grid35 6 7232 :=
  storeProjection grid35 CommonBands.hb14464k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7296 : AtomSource grid35 6 7296 :=
  storeProjection grid35 CommonBands.hb14592k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7296 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7360 : AtomSource grid35 6 7360 :=
  storeProjection grid35 CommonBands.hb14720k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7424 : AtomSource grid35 6 7424 :=
  storeProjection grid35 CommonBands.hb14848k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7424 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7488 : AtomSource grid35 6 7488 :=
  storeProjection grid35 CommonBands.hb14976k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7488 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7552 : AtomSource grid35 6 7552 :=
  storeProjection grid35 CommonBands.hb15104k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7552 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7616 : AtomSource grid35 6 7616 :=
  storeProjection grid35 CommonBands.hb15232k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7616 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7680 : AtomSource grid35 6 7680 :=
  storeProjection grid35 CommonBands.hb15360k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7744 : AtomSource grid35 6 7744 :=
  storeProjection grid35 CommonBands.hb15488k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7744 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7808 : AtomSource grid35 6 7808 :=
  storeProjection grid35 CommonBands.hb15616k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7872 : AtomSource grid35 6 7872 :=
  storeProjection grid35 CommonBands.hb15744k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T7936 : AtomSource grid35 6 7936 :=
  storeProjection grid35 CommonBands.hb15872k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8000 : AtomSource grid35 6 8000 :=
  storeProjection grid35 CommonBands.hb16000k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8000 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8064 : AtomSource grid35 6 8064 :=
  storeProjection grid35 CommonBands.hb16128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8128 : AtomSource grid35 6 8128 :=
  storeProjection grid35 CommonBands.hb16256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8128 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8192 : AtomSource grid35 6 8192 :=
  storeProjection grid35 CommonBands.hb16384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8256 : AtomSource grid35 6 8256 :=
  storeProjection grid35 CommonBands.hb16512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8320 : AtomSource grid35 6 8320 :=
  storeProjection grid35 CommonBands.hb16640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8384 : AtomSource grid35 6 8384 :=
  storeProjection grid35 CommonBands.hb16768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8448 : AtomSource grid35 6 8448 :=
  storeProjection grid35 CommonBands.hb16896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8448 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8512 : AtomSource grid35 6 8512 :=
  storeProjection grid35 CommonBands.hb17024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8576 : AtomSource grid35 6 8576 :=
  storeProjection grid35 CommonBands.hb17152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8640 : AtomSource grid35 6 8640 :=
  storeProjection grid35 CommonBands.hb17280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8640 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8704 : AtomSource grid35 6 8704 :=
  storeProjection grid35 CommonBands.hb17408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8768 : AtomSource grid35 6 8768 :=
  storeProjection grid35 CommonBands.hb17536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8832 : AtomSource grid35 6 8832 :=
  storeProjection grid35 CommonBands.hb17664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8896 : AtomSource grid35 6 8896 :=
  storeProjection grid35 CommonBands.hb17792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T8960 : AtomSource grid35 6 8960 :=
  storeProjection grid35 CommonBands.hb17920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8960 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9024 : AtomSource grid35 6 9024 :=
  storeProjection grid35 CommonBands.hb18048k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9088 : AtomSource grid35 6 9088 :=
  storeProjection grid35 CommonBands.hb18176k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9088 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9152 : AtomSource grid35 6 9152 :=
  storeProjection grid35 CommonBands.hb18304k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9152 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9216 : AtomSource grid35 6 9216 :=
  storeProjection grid35 CommonBands.hb18432k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9280 : AtomSource grid35 6 9280 :=
  storeProjection grid35 CommonBands.hb18560k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9344 : AtomSource grid35 6 9344 :=
  storeProjection grid35 CommonBands.hb18688k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9408 : AtomSource grid35 6 9408 :=
  storeProjection grid35 CommonBands.hb18816k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9408 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9472 : AtomSource grid35 6 9472 :=
  storeProjection grid35 CommonBands.hb18944k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9472 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9536 : AtomSource grid35 6 9536 :=
  storeProjection grid35 CommonBands.hb19072k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9536 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9600 : AtomSource grid35 6 9600 :=
  storeProjection grid35 CommonBands.hb19200k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9600 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9664 : AtomSource grid35 6 9664 :=
  storeProjection grid35 CommonBands.hb19328k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9664 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9728 : AtomSource grid35 6 9728 :=
  storeProjection grid35 CommonBands.hb19456k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9728 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9792 : AtomSource grid35 6 9792 :=
  storeProjection grid35 CommonBands.hb19584k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9792 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9856 : AtomSource grid35 6 9856 :=
  storeProjection grid35 CommonBands.hb19712k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9856 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9920 : AtomSource grid35 6 9920 :=
  storeProjection grid35 CommonBands.hb19840k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9920 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T9984 : AtomSource grid35 6 9984 :=
  storeProjection grid35 CommonBands.hb19968k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9984 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10048 : AtomSource grid35 6 10048 :=
  storeProjection grid35 CommonBands.hb20096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10112 : AtomSource grid35 6 10112 :=
  storeProjection grid35 CommonBands.hb20224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10176 : AtomSource grid35 6 10176 :=
  storeProjection grid35 CommonBands.hb20352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10176 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1024 : AtomSource grid35 6 1024 :=
  storeProjection grid35 CommonBands.hb2048k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1088 : AtomSource grid35 6 1088 :=
  storeProjection grid35 CommonBands.hb2176k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1088 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1152 : AtomSource grid35 6 1152 :=
  storeProjection grid35 CommonBands.hb2304k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1152 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1216 : AtomSource grid35 6 1216 :=
  storeProjection grid35 CommonBands.hb2432k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1280 : AtomSource grid35 6 1280 :=
  storeProjection grid35 CommonBands.hb2560k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1344 : AtomSource grid35 6 1344 :=
  storeProjection grid35 CommonBands.hb2688k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1408 : AtomSource grid35 6 1408 :=
  storeProjection grid35 CommonBands.hb2816k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1408 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1472 : AtomSource grid35 6 1472 :=
  storeProjection grid35 CommonBands.hb2944k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1472 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10752 : AtomSource grid35 6 10752 :=
  storeProjection grid35 CommonBands.hb21504k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10816 : AtomSource grid35 6 10816 :=
  storeProjection grid35 CommonBands.hb21632k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10880 : AtomSource grid35 6 10880 :=
  storeProjection grid35 CommonBands.hb21760k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T10944 : AtomSource grid35 6 10944 :=
  storeProjection grid35 CommonBands.hb21888k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11008 : AtomSource grid35 6 11008 :=
  storeProjection grid35 CommonBands.hb22016k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11072 : AtomSource grid35 6 11072 :=
  storeProjection grid35 CommonBands.hb22144k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11136 : AtomSource grid35 6 11136 :=
  storeProjection grid35 CommonBands.hb22272k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11200 : AtomSource grid35 6 11200 :=
  storeProjection grid35 CommonBands.hb22400k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11200 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11264 : AtomSource grid35 6 11264 :=
  storeProjection grid35 CommonBands.hb22528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11328 : AtomSource grid35 6 11328 :=
  storeProjection grid35 CommonBands.hb22656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11392 : AtomSource grid35 6 11392 :=
  storeProjection grid35 CommonBands.hb22784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11456 : AtomSource grid35 6 11456 :=
  storeProjection grid35 CommonBands.hb22912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11520 : AtomSource grid35 6 11520 :=
  storeProjection grid35 CommonBands.hb23040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11520 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11584 : AtomSource grid35 6 11584 :=
  storeProjection grid35 CommonBands.hb23168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11648 : AtomSource grid35 6 11648 :=
  storeProjection grid35 CommonBands.hb23296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11712 : AtomSource grid35 6 11712 :=
  storeProjection grid35 CommonBands.hb23424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11712 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11776 : AtomSource grid35 6 11776 :=
  storeProjection grid35 CommonBands.hb23552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11840 : AtomSource grid35 6 11840 :=
  storeProjection grid35 CommonBands.hb23680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11904 : AtomSource grid35 6 11904 :=
  storeProjection grid35 CommonBands.hb23808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T11968 : AtomSource grid35 6 11968 :=
  storeProjection grid35 CommonBands.hb23936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12032 : AtomSource grid35 6 12032 :=
  storeProjection grid35 CommonBands.hb24064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12096 : AtomSource grid35 6 12096 :=
  storeProjection grid35 CommonBands.hb24192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12160 : AtomSource grid35 6 12160 :=
  storeProjection grid35 CommonBands.hb24320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12224 : AtomSource grid35 6 12224 :=
  storeProjection grid35 CommonBands.hb24448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12288 : AtomSource grid35 6 12288 :=
  storeProjection grid35 CommonBands.hb24576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12352 : AtomSource grid35 6 12352 :=
  storeProjection grid35 CommonBands.hb24704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12416 : AtomSource grid35 6 12416 :=
  storeProjection grid35 CommonBands.hb24832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12480 : AtomSource grid35 6 12480 :=
  storeProjection grid35 CommonBands.hb24960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12544 : AtomSource grid35 6 12544 :=
  storeProjection grid35 CommonBands.hb25088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12608 : AtomSource grid35 6 12608 :=
  storeProjection grid35 CommonBands.hb25216k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12672 : AtomSource grid35 6 12672 :=
  storeProjection grid35 CommonBands.hb25344k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12736 : AtomSource grid35 6 12736 :=
  storeProjection grid35 CommonBands.hb25472k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12736 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13824 : AtomSource grid35 6 13824 :=
  storeProjection grid35 CommonBands.hb27648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13888 : AtomSource grid35 6 13888 :=
  storeProjection grid35 CommonBands.hb27776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13952 : AtomSource grid35 6 13952 :=
  storeProjection grid35 CommonBands.hb27904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14016 : AtomSource grid35 6 14016 :=
  storeProjection grid35 CommonBands.hb28032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14080 : AtomSource grid35 6 14080 :=
  storeProjection grid35 CommonBands.hb28160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14080 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14144 : AtomSource grid35 6 14144 :=
  storeProjection grid35 CommonBands.hb28288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14208 : AtomSource grid35 6 14208 :=
  storeProjection grid35 CommonBands.hb28416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14272 : AtomSource grid35 6 14272 :=
  storeProjection grid35 CommonBands.hb28544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14272 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14336 : AtomSource grid35 6 14336 :=
  storeProjection grid35 CommonBands.hb28672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14400 : AtomSource grid35 6 14400 :=
  storeProjection grid35 CommonBands.hb28800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14464 : AtomSource grid35 6 14464 :=
  storeProjection grid35 CommonBands.hb28928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14528 : AtomSource grid35 6 14528 :=
  storeProjection grid35 CommonBands.hb29056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14592 : AtomSource grid35 6 14592 :=
  storeProjection grid35 CommonBands.hb29184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14656 : AtomSource grid35 6 14656 :=
  storeProjection grid35 CommonBands.hb29312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14720 : AtomSource grid35 6 14720 :=
  storeProjection grid35 CommonBands.hb29440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14784 : AtomSource grid35 6 14784 :=
  storeProjection grid35 CommonBands.hb29568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14784 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14848 : AtomSource grid35 6 14848 :=
  storeProjection grid35 CommonBands.hb29696k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14912 : AtomSource grid35 6 14912 :=
  storeProjection grid35 CommonBands.hb29824k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T14976 : AtomSource grid35 6 14976 :=
  storeProjection grid35 CommonBands.hb29952k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15040 : AtomSource grid35 6 15040 :=
  storeProjection grid35 CommonBands.hb30080k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15104 : AtomSource grid35 6 15104 :=
  storeProjection grid35 CommonBands.hb30208k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15168 : AtomSource grid35 6 15168 :=
  storeProjection grid35 CommonBands.hb30336k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15232 : AtomSource grid35 6 15232 :=
  storeProjection grid35 CommonBands.hb30464k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15296 : AtomSource grid35 6 15296 :=
  storeProjection grid35 CommonBands.hb30592k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15296 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1536 : AtomSource grid35 6 1536 :=
  storeProjection grid35 CommonBands.hb3072k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1536 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1600 : AtomSource grid35 6 1600 :=
  storeProjection grid35 CommonBands.hb3200k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1600 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1664 : AtomSource grid35 6 1664 :=
  storeProjection grid35 CommonBands.hb3328k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1664 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1728 : AtomSource grid35 6 1728 :=
  storeProjection grid35 CommonBands.hb3456k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1728 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1792 : AtomSource grid35 6 1792 :=
  storeProjection grid35 CommonBands.hb3584k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1792 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1856 : AtomSource grid35 6 1856 :=
  storeProjection grid35 CommonBands.hb3712k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1856 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1920 : AtomSource grid35 6 1920 :=
  storeProjection grid35 CommonBands.hb3840k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1920 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T1984 : AtomSource grid35 6 1984 :=
  storeProjection grid35 CommonBands.hb3968k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1984 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15360 : AtomSource grid35 6 15360 :=
  storeProjection grid35 CommonBands.hb30720k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15424 : AtomSource grid35 6 15424 :=
  storeProjection grid35 CommonBands.hb30848k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15424 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15488 : AtomSource grid35 6 15488 :=
  storeProjection grid35 CommonBands.hb30976k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15488 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15552 : AtomSource grid35 6 15552 :=
  storeProjection grid35 CommonBands.hb31104k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15552 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15616 : AtomSource grid35 6 15616 :=
  storeProjection grid35 CommonBands.hb31232k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15616 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15680 : AtomSource grid35 5 15680 :=
  storeProjection grid35 CommonBands.hb31360k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15712 : AtomSource grid35 5 15712 :=
  storeProjection grid35 CommonBands.hb31424k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15712 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15744 : AtomSource grid35 5 15744 :=
  storeProjection grid35 CommonBands.hb31488k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15744 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15776 : AtomSource grid35 5 15776 :=
  storeProjection grid35 CommonBands.hb31552k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15808 : AtomSource grid35 5 15808 :=
  storeProjection grid35 CommonBands.hb31616k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15840 : AtomSource grid35 5 15840 :=
  storeProjection grid35 CommonBands.hb31680k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15872 : AtomSource grid35 5 15872 :=
  storeProjection grid35 CommonBands.hb31744k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15904 : AtomSource grid35 5 15904 :=
  storeProjection grid35 CommonBands.hb31808k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15936 : AtomSource grid35 5 15936 :=
  storeProjection grid35 CommonBands.hb31872k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T15968 : AtomSource grid35 5 15968 :=
  storeProjection grid35 CommonBands.hb31936k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16000 : AtomSource grid35 5 16000 :=
  storeProjection grid35 CommonBands.hb32000k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16000 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16032 : AtomSource grid35 5 16032 :=
  storeProjection grid35 CommonBands.hb32064k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16064 : AtomSource grid35 5 16064 :=
  storeProjection grid35 CommonBands.hb32128k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16096 : AtomSource grid35 5 16096 :=
  storeProjection grid35 CommonBands.hb32192k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16128 : AtomSource grid35 5 16128 :=
  storeProjection grid35 CommonBands.hb32256k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16160 : AtomSource grid35 5 16160 :=
  storeProjection grid35 CommonBands.hb32320k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16192 : AtomSource grid35 5 16192 :=
  storeProjection grid35 CommonBands.hb32384k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16224 : AtomSource grid35 5 16224 :=
  storeProjection grid35 CommonBands.hb32448k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16256 : AtomSource grid35 5 16256 :=
  storeProjection grid35 CommonBands.hb32512k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16256 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16464 : AtomSource grid35 4 16464 :=
  storeProjection grid35 CommonBands.hb32928k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16480 : AtomSource grid35 4 16480 :=
  storeProjection grid35 CommonBands.hb32960k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16496 : AtomSource grid35 4 16496 :=
  storeProjection grid35 CommonBands.hb32992k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16512 : AtomSource grid35 4 16512 :=
  storeProjection grid35 CommonBands.hb33024k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16528 : AtomSource grid35 4 16528 :=
  storeProjection grid35 CommonBands.hb33056k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16544 : AtomSource grid35 4 16544 :=
  storeProjection grid35 CommonBands.hb33088k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16560 : AtomSource grid35 4 16560 :=
  storeProjection grid35 CommonBands.hb33120k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16576 : AtomSource grid35 4 16576 :=
  storeProjection grid35 CommonBands.hb33152k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16576 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16592 : AtomSource grid35 4 16592 :=
  storeProjection grid35 CommonBands.hb33184k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16608 : AtomSource grid35 4 16608 :=
  storeProjection grid35 CommonBands.hb33216k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16624 : AtomSource grid35 4 16624 :=
  storeProjection grid35 CommonBands.hb33248k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16640 : AtomSource grid35 4 16640 :=
  storeProjection grid35 CommonBands.hb33280k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16656 : AtomSource grid35 4 16656 :=
  storeProjection grid35 CommonBands.hb33312k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16672 : AtomSource grid35 4 16672 :=
  storeProjection grid35 CommonBands.hb33344k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16688 : AtomSource grid35 4 16688 :=
  storeProjection grid35 CommonBands.hb33376k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16688 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16704 : AtomSource grid35 4 16704 :=
  storeProjection grid35 CommonBands.hb33408k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16704 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16720 : AtomSource grid35 4 16720 :=
  storeProjection grid35 CommonBands.hb33440k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16736 : AtomSource grid35 4 16736 :=
  storeProjection grid35 CommonBands.hb33472k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16736 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16752 : AtomSource grid35 4 16752 :=
  storeProjection grid35 CommonBands.hb33504k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16768 : AtomSource grid35 4 16768 :=
  storeProjection grid35 CommonBands.hb33536k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16784 : AtomSource grid35 4 16784 :=
  storeProjection grid35 CommonBands.hb33568k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16784 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16800 : AtomSource grid35 4 16800 :=
  storeProjection grid35 CommonBands.hb33600k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16816 : AtomSource grid35 4 16816 :=
  storeProjection grid35 CommonBands.hb33632k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16832 : AtomSource grid35 4 16832 :=
  storeProjection grid35 CommonBands.hb33664k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16832 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16848 : AtomSource grid35 4 16848 :=
  storeProjection grid35 CommonBands.hb33696k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16864 : AtomSource grid35 4 16864 :=
  storeProjection grid35 CommonBands.hb33728k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16880 : AtomSource grid35 4 16880 :=
  storeProjection grid35 CommonBands.hb33760k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16896 : AtomSource grid35 4 16896 :=
  storeProjection grid35 CommonBands.hb33792k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16912 : AtomSource grid35 4 16912 :=
  storeProjection grid35 CommonBands.hb33824k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16928 : AtomSource grid35 4 16928 :=
  storeProjection grid35 CommonBands.hb33856k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16944 : AtomSource grid35 4 16944 :=
  storeProjection grid35 CommonBands.hb33888k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16960 : AtomSource grid35 4 16960 :=
  storeProjection grid35 CommonBands.hb33920k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16976 : AtomSource grid35 4 16976 :=
  storeProjection grid35 CommonBands.hb33952k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T16992 : AtomSource grid35 4 16992 :=
  storeProjection grid35 CommonBands.hb33984k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17008 : AtomSource grid35 4 17008 :=
  storeProjection grid35 CommonBands.hb34016k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17024 : AtomSource grid35 4 17024 :=
  storeProjection grid35 CommonBands.hb34048k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17040 : AtomSource grid35 4 17040 :=
  storeProjection grid35 CommonBands.hb34080k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17056 : AtomSource grid35 4 17056 :=
  storeProjection grid35 CommonBands.hb34112k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17056 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17072 : AtomSource grid35 4 17072 :=
  storeProjection grid35 CommonBands.hb34144k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17088 : AtomSource grid35 4 17088 :=
  storeProjection grid35 CommonBands.hb34176k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17088 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17104 : AtomSource grid35 3 17104 :=
  storeProjection grid35 CommonBands.hb34208k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17112 : AtomSource grid35 3 17112 :=
  storeProjection grid35 CommonBands.hb34224k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17120 : AtomSource grid35 3 17120 :=
  storeProjection grid35 CommonBands.hb34240k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17128 : AtomSource grid35 3 17128 :=
  storeProjection grid35 CommonBands.hb34256k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17136 : AtomSource grid35 3 17136 :=
  storeProjection grid35 CommonBands.hb34272k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17144 : AtomSource grid35 3 17144 :=
  storeProjection grid35 CommonBands.hb34288k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17152 : AtomSource grid35 3 17152 :=
  storeProjection grid35 CommonBands.hb34304k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17152 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17160 : AtomSource grid35 3 17160 :=
  storeProjection grid35 CommonBands.hb34320k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17160 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17168 : AtomSource grid35 3 17168 :=
  storeProjection grid35 CommonBands.hb34336k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17176 : AtomSource grid35 3 17176 :=
  storeProjection grid35 CommonBands.hb34352k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17184 : AtomSource grid35 3 17184 :=
  storeProjection grid35 CommonBands.hb34368k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17192 : AtomSource grid35 3 17192 :=
  storeProjection grid35 CommonBands.hb34384k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17200 : AtomSource grid35 3 17200 :=
  storeProjection grid35 CommonBands.hb34400k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17208 : AtomSource grid35 3 17208 :=
  storeProjection grid35 CommonBands.hb34416k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17216 : AtomSource grid35 3 17216 :=
  storeProjection grid35 CommonBands.hb34432k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17224 : AtomSource grid35 3 17224 :=
  storeProjection grid35 CommonBands.hb34448k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17232 : AtomSource grid35 3 17232 :=
  storeProjection grid35 CommonBands.hb34464k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17240 : AtomSource grid35 3 17240 :=
  storeProjection grid35 CommonBands.hb34480k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17248 : AtomSource grid35 3 17248 :=
  storeProjection grid35 CommonBands.hb34496k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17256 : AtomSource grid35 3 17256 :=
  storeProjection grid35 CommonBands.hb34512k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17264 : AtomSource grid35 3 17264 :=
  storeProjection grid35 CommonBands.hb34528k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17272 : AtomSource grid35 3 17272 :=
  storeProjection grid35 CommonBands.hb34544k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17280 : AtomSource grid35 3 17280 :=
  storeProjection grid35 CommonBands.hb34560k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17288 : AtomSource grid35 3 17288 :=
  storeProjection grid35 CommonBands.hb34576k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17288 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17296 : AtomSource grid35 3 17296 :=
  storeProjection grid35 CommonBands.hb34592k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17296 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17304 : AtomSource grid35 3 17304 :=
  storeProjection grid35 CommonBands.hb34608k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17312 : AtomSource grid35 3 17312 :=
  storeProjection grid35 CommonBands.hb34624k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17320 : AtomSource grid35 3 17320 :=
  storeProjection grid35 CommonBands.hb34640k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17328 : AtomSource grid35 3 17328 :=
  storeProjection grid35 CommonBands.hb34656k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17336 : AtomSource grid35 3 17336 :=
  storeProjection grid35 CommonBands.hb34672k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17344 : AtomSource grid35 3 17344 :=
  storeProjection grid35 CommonBands.hb34688k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17352 : AtomSource grid35 3 17352 :=
  storeProjection grid35 CommonBands.hb34704k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17352 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17360 : AtomSource grid35 3 17360 :=
  storeProjection grid35 CommonBands.hb34720k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T17368 : AtomSource grid35 1 17368 :=
  storeProjection grid35 CommonBands.hb34736k2 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17368 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2560 : AtomSource grid35 6 2560 :=
  storeProjection grid35 CommonBands.hb5120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2624 : AtomSource grid35 6 2624 :=
  storeProjection grid35 CommonBands.hb5248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2688 : AtomSource grid35 6 2688 :=
  storeProjection grid35 CommonBands.hb5376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2688 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2752 : AtomSource grid35 6 2752 :=
  storeProjection grid35 CommonBands.hb5504k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2816 : AtomSource grid35 6 2816 :=
  storeProjection grid35 CommonBands.hb5632k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2880 : AtomSource grid35 6 2880 :=
  storeProjection grid35 CommonBands.hb5760k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T2944 : AtomSource grid35 6 2944 :=
  storeProjection grid35 CommonBands.hb5888k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3008 : AtomSource grid35 6 3008 :=
  storeProjection grid35 CommonBands.hb6016k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3008 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3072 : AtomSource grid35 6 3072 :=
  storeProjection grid35 CommonBands.hb6144k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3136 : AtomSource grid35 6 3136 :=
  storeProjection grid35 CommonBands.hb6272k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3200 : AtomSource grid35 6 3200 :=
  storeProjection grid35 CommonBands.hb6400k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3264 : AtomSource grid35 6 3264 :=
  storeProjection grid35 CommonBands.hb6528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3328 : AtomSource grid35 6 3328 :=
  storeProjection grid35 CommonBands.hb6656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3392 : AtomSource grid35 6 3392 :=
  storeProjection grid35 CommonBands.hb6784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3456 : AtomSource grid35 6 3456 :=
  storeProjection grid35 CommonBands.hb6912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3520 : AtomSource grid35 6 3520 :=
  storeProjection grid35 CommonBands.hb7040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3520 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3584 : AtomSource grid35 6 3584 :=
  storeProjection grid35 CommonBands.hb7168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3648 : AtomSource grid35 6 3648 :=
  storeProjection grid35 CommonBands.hb7296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3712 : AtomSource grid35 6 3712 :=
  storeProjection grid35 CommonBands.hb7424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3712 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3776 : AtomSource grid35 6 3776 :=
  storeProjection grid35 CommonBands.hb7552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3840 : AtomSource grid35 6 3840 :=
  storeProjection grid35 CommonBands.hb7680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3904 : AtomSource grid35 6 3904 :=
  storeProjection grid35 CommonBands.hb7808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T3968 : AtomSource grid35 6 3968 :=
  storeProjection grid35 CommonBands.hb7936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4032 : AtomSource grid35 6 4032 :=
  storeProjection grid35 CommonBands.hb8064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4032 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4096 : AtomSource grid35 6 4096 :=
  storeProjection grid35 CommonBands.hb8192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4160 : AtomSource grid35 6 4160 :=
  storeProjection grid35 CommonBands.hb8320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4224 : AtomSource grid35 6 4224 :=
  storeProjection grid35 CommonBands.hb8448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4288 : AtomSource grid35 6 4288 :=
  storeProjection grid35 CommonBands.hb8576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4352 : AtomSource grid35 6 4352 :=
  storeProjection grid35 CommonBands.hb8704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4416 : AtomSource grid35 6 4416 :=
  storeProjection grid35 CommonBands.hb8832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4480 : AtomSource grid35 6 4480 :=
  storeProjection grid35 CommonBands.hb8960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4544 : AtomSource grid35 6 4544 :=
  storeProjection grid35 CommonBands.hb9088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4544 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4608 : AtomSource grid35 6 4608 :=
  storeProjection grid35 CommonBands.hb9216k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4672 : AtomSource grid35 6 4672 :=
  storeProjection grid35 CommonBands.hb9344k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4736 : AtomSource grid35 6 4736 :=
  storeProjection grid35 CommonBands.hb9472k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4736 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4800 : AtomSource grid35 6 4800 :=
  storeProjection grid35 CommonBands.hb9600k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4864 : AtomSource grid35 6 4864 :=
  storeProjection grid35 CommonBands.hb9728k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4928 : AtomSource grid35 6 4928 :=
  storeProjection grid35 CommonBands.hb9856k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T4992 : AtomSource grid35 6 4992 :=
  storeProjection grid35 CommonBands.hb9984k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T5056 : AtomSource grid35 6 5056 :=
  storeProjection grid35 CommonBands.hb10112k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5056 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket35

namespace SourceBucketTable35Details
end SourceBucketTable35Details
open SourceBucketTable35Details

private def SourceBucketTable35Details.counts (a : ℕ) := lane 32 a 0x5c3f88005c3f89005c3f88005c3f7b00000000005c3f7800000000005c3f81005c3f7e00000000005c3f82005c3f80005c3f7d0000000000000000005c3f86005c3f79005c3f7f005c3f7c0000000000000000005c3f7b005c3f81005c3f8100000000005c3f87005c3f8900000000005c3f8400000000005c3f7b005c3f81005c3f80005c3f8300000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0xa605b4c00000a66b70670000a6d1c9bd0000a738f84f0000a7a0c91a0000a8093e1d0000a87221be0000a8dc8fd50000a947aa8c0000a9b374170000aa1fb36d0000aa8ce1660000aafb3f810000ab6a95ba0000abda69a60000ac4cc3110000acbfa1190000ad32c1e20000ada669170000ae1bf09b0000ae9204390000af085e620000af7f469f0000aff82ace0000b072844e0000b0ed298d0000b16867660000b1e3f21a0000b26102c70000b2de629a0000b35da5ae0000b3de86b80000b461bd4f0000b4e5a29e0000b56aeae30000b5f0e7720000b677f60b0000b70078ea0000b789b8f10000b81418930000b89f9c900000b92cadf30000b9bbbcb00000ba4c6d610000badf361d0000bb73b6fc0000bc0988ca0000bca03e8c0000bd39b0bb0000bdd39a220000be6eed910000bf0bb1c10000bfa96f980000c047ab6e0000c0e8693b0000c18c44c40000c230a8460000c2d61e630000c37d37320000c425fb100000c4cf4f2f0000c57a59e70000c627242f0000c6d6ed170000c7888edd0000c83ad0790000c8eef8680000c9a511250000ca5e7e1c0000cb19f9890000cbdbe8cf0000cc9e96aa0000cd65db7b0000ce2f80cd0000cefac3eb0000cfc956dc0000d0999c280000d16d5bee0000d2468c9f0000d3219dab0000d3fda2040000d4db935a0000d5bd79070000d6a26df20000d78978ed0000d873b77e0000d95f0c540000da4ff8280000db420a610000dc3a07c50000dd36f7b30000de36740a0000df3b31750000e044048f0000e14fa32d0000e25f8fd70000e373ee960000e48e75f30000e5adcaad0000e6d06a750000e7f4b70e0000e921b0160000ea541dc70000eb9413f20000ecd820e40000ee1e43520000ef68a5930000f0c2d11c0000f22938130000f3922c130000f500566e0000f6769c2b0000f7efaa470000f97152820000fafbfbac0000fc9013f90000fe34f0bc0000ffdd531800010190a31c0001034b8dad0001050a5f3f000106d13492000108b1e7ed00010aaf97f100010cb274a200010ebffd06000110d3062d00011303661b0001153a08e60001178452a2000119e3accf00011c51ee8000011ed7f80100012177ad1d00012420665f000126fa18b4000129de721200012ce4b42d00013003591f00013384f08400013727785400013adb64c600013eb4213d000142a05da2000146b6037100014b29a6e600014fefac89000154f3920d00015a60fe2800015ff58dc2000165df66e300016c5e27360001731544d600017a8f0060000182fd0a5400018c33d3b7000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x400593100f6840058977ac9f40057fdfd84840057648c3e440056cb241624005631c4e8440055986bea440054ff286544005465ee29a40053ccbd531400533392cec400529a74fc94005201671964005168662d540050cf6bb2340050369221c4004f9dbf2c04004f04ef90c4004e6c26acf4004dd375a354004d3acb71b4004ca224a694004c0984cd64004b70fd51b4004ad88792f4004a401566940049a7aa5d1400490f42f374004876ed8a240047de9bda540047466030940046ae3729b400461628933400457e21ad940044e62a3ac400444e3a97d40043b656b70400431e828cf4004286b670b40041eef654440041574259640040bf9ead140040280fc294003f909190f4003ef92886a4003e61d0a594003dca85de44003d3343ce34003c9c1c4aa4003c04f93e34003b6de3c0c4003ad6dbcba4003a3fdd13d40039a8e2dd54003911fff72400387b395a540037e4778e7400374dbf4a140036b7158e240036207a7fb4003589e463840034f35d219400345ce4db540033c685e764003330365f64003299ec1474003203b1683400316d86a0a40030d776914400304176c0f4002faba8e584002f15e0b3e4002e803ae2b4002deaa69924002d551e0fe4002cbfad6d34002c2a48d8a4002b94fcb2d4002affd5f364002a6abbea640029d5a83c64002940a16b240028abb4b344002816dbe7640027821074540026ed594934002658a8f9d40025c41b50c400252f94aee400249b31bfc4002406ebeb74002372b4dc240022de9be2f400224a99dff40021b6a74804002122cc42c400208f093384001ffb66b0b4001f67dd0464001ed4643264001e40f3e784001dadaec0b4001d1a841574001c879927e4001bf4c10764001b61f26004001acf36cc34001a3cc01c640019aa7caab400191843bf440018861ff1740017f41c75c400176223e5e40016d04cae6400163e9774840015ad05227400151baecae400148a64c2b40013f94045f40013683549c40012d7374d340012465384440011b5c1695400112585c7940010955903640010054a7754000f754b56a4000ee59ba574000e55fc4f24000dc68f4734000d37565494000ca8412d54000c19636144000b8abf26f4000afc2e9444000a6e0485140009dfefdfa40009521d57a40008c4787e64000837801cb40007aabcdcb400071e150854000691a5666400060552b3440005793b9bf40004eda397a4000462729b240003d78a7a2400034d16fce40002c2cc7424000238d784540001af6d10e400012633d98400009d98edf4000015af57e3ffff8e4907e400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x4005931019f740058977b75b40057fdfe48640057648d07540056cb24cc94005631c5bc040055986cb3b40054ff292624005465ef06240053ccbe39b400533393bfb400529a75e1740052016808a40051686709940050cf6c8e7400503692faa4004f9dc01974004f04f08514004e6c27bb04004dd37697a4004d3acc5a04004ca2258114004c09859f74004b70fe28f4004ad8886874004a40162af40049a7ab1fb400490f439e14004876ee3ae40047de9c803400474660d5440046ae37c94400461629398400457e2263440044e62af92400444e3b4fc40043b6576e0400431e834e24004286b72c040041eef718d40041574312140040bf9f6f840040281069c4003f90922804003ef92924f4003e61d15694003dca867f24003d33446e44003c9c1cf154003c04f9f794003b6de46284003ad6dc7144003a3fddb2a40039a8e3894400391200973400387b39f2d40037e478215400374dbfee040036b7163b240036207b3014003589e50e240034f35dc71400345ce582840033c686a4840033303726b4003299eccfd4003203b228a400316d8744540030d7773854003041776ec4002faba98e44002f15e15074002e803b73d4002deaa72384002d551e8e84002cbfadde54002c2a493384002b94fcfe74002affd646c4002a6abc47040029d5a8a514002940a1e7f40028abb540e4002816dc5d8400278210e2140026ed59bbd4002658a979f40025c41bd92400252f953f9400249b323e34002406ec5fc4002372b557940022de9c574400224a9a3eb40021b6a7ba44002122ccb56400208f09a614001ffb6726b4001f67dd8954001ed464bdf4001e40f46ad4001dadaf2e64001d1a847784001c87999594001bf4c177d4001b61f2c364001acf372f54001a3cc072340019aa7d1154001918441d74001886204d840017f41cd0c40017622438440016d04cead400163e97c0f40015ad05634400151baf16f400148a6512140013f9408bd400136835a1540012d737a65400124653f5c40011b5c1dac4001125862db40010955962c40010054adb94000f754bc4b4000ee59c0674000e55fcb8f4000dc68fb1f4000d3756c424000ca841a064000c1963dfa4000b8abf9534000afc2ef264000a6e04e1940009dff029c40009521d9cf40008c478dd44000837806a140007aabd41e400071e156264000691a5bd540006055304740005793bf5040004eda3e8d400046272ebe40003d78ac95400034d1745c40002c2ccc2b4000238d7d4040001af6d5ab40001263414c400009d9921c4000015af8223ffff8e491df400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.counts_at_baseCertificate : PLift (∀ a : Fin 35, a.val.Coprime 35 → counts a.val=wheelStage35.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable35Details.counts_at_base : ∀ a : Fin 35, a.val.Coprime 35 → counts a.val=wheelStage35.count a.val (10^9) := SourceBucketTable35Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density35*fixedSlope (divisorRep i.val) ∧
    density35*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density35 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable35Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density35*fixedSlope (divisorRep i.val) ∧
    density35*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable35Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 1 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 1 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 1 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 1 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 1 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 2 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 2 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 2 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 2 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 2 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds3Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 3 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 3 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 3 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds3 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 3 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 3 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds3Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 4 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 4 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 4 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 4 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 4 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds6Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 6 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 6 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 6 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds6 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 6 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 6 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds6Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 8 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 8 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 8 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 8 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 8 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds9Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 9 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 9 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 9 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds9 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 9 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 9 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds9Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds11Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 11 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 11 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 11 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds11 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 11 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 11 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds12Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 12 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 12 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 12 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds12 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 12 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 12 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds12Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds13Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 13 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 13 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 13 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds13 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 13 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 13 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds13Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds16Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 16 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 16 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 16 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds16 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 16 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 16 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds17Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 17 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 17 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 17 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds17 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 17 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 17 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds17Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds18Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 18 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 18 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 18 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds18 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 18 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 18 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds18Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds19Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 19 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 19 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 19 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds19 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 19 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 19 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds19Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds22Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 22 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 22 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 22 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds22 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 22 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 22 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds22Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds23Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 23 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 23 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 23 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds23 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 23 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 23 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds23Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds24Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 24 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 24 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 24 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds24 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 24 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 24 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds24Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds26Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 26 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 26 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 26 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds26 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 26 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 26 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds26Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds27Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 27 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 27 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 27 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds27 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 27 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 27 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds27Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds29Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 29 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 29 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 29 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds29 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 29 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 29 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds29Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds31Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 31 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 31 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 31 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds31 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 31 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 31 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds31Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds32Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 32 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 32 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 32 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds32 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 32 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 32 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds32Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds33Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 33 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 33 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 33 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds33 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 33 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 33 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds33Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable35Details.bounds34Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 34 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 34 (divisorRep i.val) counts density35 ≤ offsetHigh i.val) :=
  ⟨checkOffset 35 34 counts density35 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable35Details.bounds34 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 35 34 (divisorRep i.val) counts density35 ∧
    storedOffset true 35 34 (divisorRep i.val) counts density35 ≤ offsetHigh i.val := SourceBucketTable35Details.bounds34Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 35) (hc : a.Coprime 35) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density35*fixedSlope b ∧ density35*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 35 a b wheelStage35.count density35 ∧
    fixedOffset true 35 a b wheelStage35.count density35 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 35, r.val.Coprime 35 → offsetLow i.val ≤ storedOffset false 35 r.val (divisorRep i.val) counts density35 ∧
      storedOffset true 35 r.val (divisorRep i.val) counts density35 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 35) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact bounds3 i
    · exact bounds4 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 5 35) h)
    · exact bounds6 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 7 35) h)
    · exact bounds8 i
    · exact bounds9 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 10 35) h)
    · exact bounds11 i
    · exact bounds12 i
    · exact bounds13 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 14 35) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 15 35) h)
    · exact bounds16 i
    · exact bounds17 i
    · exact bounds18 i
    · exact bounds19 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 20 35) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 21 35) h)
    · exact bounds22 i
    · exact bounds23 i
    · exact bounds24 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 25 35) h)
    · exact bounds26 i
    · exact bounds27 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 28 35) h)
    · exact bounds29 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 30 35) h)
    · exact bounds31 i
    · exact bounds32 i
    · exact bounds33 i
    · exact bounds34 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 35 a (divisorRep i.val) counts density35=fixedOffset u 35 a b wheelStage35.count density35 := by
    rw [← storedOffset_rep u 35 a b counts density35 hb]
    exact storedOffset_eq u density35 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket35

end Goldbach.SmallCompositeAP
end

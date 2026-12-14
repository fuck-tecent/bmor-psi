import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources102
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources17
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources3

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

def evaluateWord : ℕ → ℕ
  | 0 => 0x861861861861861861861861861861861861
  | 1 => 0x7df7e17e18617df7e17e18617df7e17e1861
  | 2 => 0x85f85f7e17e185f85f7e17e185f85f7e17e1
  | 3 => 0x7e17df8617e17e17df8617e17e17df8617e1
  | 4 => 0x85f81f85f8207e186082185f8207e17e07e1
  | 5 => 0x8607e08607df82185f7e18607df82181f821
  | 6 => 0x8617a186179e86185e7a186179e86185e861
  | 7 => 0x7e181f7df82085f7e082185f8208618607e1
  | 8 => 0x7e08607e07df81f7df86186086182181f821
  | 9 => 0x7df8a17e179e7df7de8a18618a27e17de861
  | 10 => 0x7e18617df7e17e18617df7e17e18617df7e1
  | 11 => 0x7e086081f8217e086081f8217e086081f821
  | 12 => 0x7df85f85f8617df85f85f8617df85f85f861
  | 13 => 0x85f7e185f7e185f7e185f7e185f7e185f7e1
  | 14 => 0x8607e081f8218607e081f8218607e081f821
  | 15 => 0x8617df7df8618617df7df8618617df7df861
  | 16 => 0x85f79f7e189e85f8628a17e17a285f7de7e1
  | 17 => 0x8607e07e085f81f8618617e07e181f81f821
  | 18 => 0x8618217df8207df8608217df8207df860861
  | 19 => 0x7e189f86189e7e17e27a17e189e7df85e7e1
  | 20 => 0x7e086086085f8217e17e17e085f81f81f821
  | 21 => 0x7df82185f8208617e08217df82085f7e0861
  | 22 => 0x7e35e3ed821760587821fee8a78a05769761
  | 23 => 0x7e2722a1d69c75886669fa239268d87a47a1
  | 24 => 0x7e17e186081f81f86081f86086081f7e17e1
  | 25 => 0x7e082082182086086081f81f8207e0820821
  | 26 => 0x7df7df7e081f82186081f7e0860821861861
  | 27 => 0x7de71e61d99c76885a99f62391a8e88a48a1
  | 28 => 0x7dd5dd158e1763b848e1f168a48a3b8e98e1
  | 29 => 0x85da63158217a3b7f8e1fee85c86058e9761
  | 30 => 0x85e92261d69c8e87e699fa2371a7588a47a1
  | 31 => 0x85f8617e081f8217e081f8607e081f8617e1
  | 32 => 0x8608208218207e07e081f81f820860820821
  | 33 => 0x86185f86081f81f7e081f7e07e08217e1861
  | 34 => 0x86291ea1d99c8d87da69f6237267687a48a1
  | 35 => 0x863a5ded8e17a057c821f1685f863b7698e1
  | _ => 0

def evaluate (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 6 j (evaluateWord i) : ℤ) - 32

def recoverWord : ℕ → ℕ
  | 0 => 0x80779aac18dcac179a80780779aac18dcac179a807800c38698800c38698698da0698698da0698698c38800698c38800968968968968
  | 1 => 0x8067acb6680049a8547fa8067acb6680049a8547faa1c80074ca1c80074c9688006989688006988b48005e48b48005e4698698968968
  | 2 => 0x8027d6b66454b667d68028027d6b66454b667d6802a1c3c88b4a1c3c88b49682609689682609688b43c8a1c8b43c8a1c968968968968
  | 3 => 0x7fa85449a800b667ac8068067acb6680049a8547fa5e48008b4a1c80074c69880096896880069874c800a1c8b48005e4968698698968
  | 4 => 0x7f18788a580075b78880f7f18788a580075b78880f8003c89688003c8968698800968698800968698c38800698c38800698698968968
  | 5 => 0x8057c475bc8875b7c48057fb83c8a53788a583c7fba1c80074c5e48008b4968260968698da069874c800a1c8b48005e4698968698968
  | 6 => 0x7eb8cc53f800ac1734815815734ac180053f8cc7eba1c3c88b45e4c3874c96880069869880096874cc385e48b43c8a1c968698698968
  | 7 => 0x7fe82a49abac49a82a7fe8027d6b66454b667d68025e4c3874ca1c3c88b4698da069896826096874cc385e48b43c8a1c698968698968
  | 8 => 0x7fb83c8a53788a583c7fb7fb83c8a53788a583c7fb5e48008b45e48008b4698da0698698da06988b48005e48b48005e4968968968968
  | 9 => 0x80f78875b8008a58787f180f78875b8008a58787f18003c89688003c8968968800698968800698698c38800698c38800698698968968
  | 10 => 0x7f986653f72453f8667f97f986653f72453f8667f9800c38698800c38698968260968968260968698c38800698c38800968968968968
  | 11 => 0x815734ac180053f8cc7eb7eb8cc53f800ac1734815a1c3c88b45e4c3874c69880096896880069874cc385e48b43c8a1c968698698968
  | 12 => 0x815734ac180053f8cc7eb815734ac180053f8cc7eb5e4c3874c5e4c3874c6988009686988009688b43c8a1c8b43c8a1c698698968968
  | 13 => 0x7f986653f72453f8667f980779aac18dcac179a8078003c8968800c38698968260968698da06989683c8800698c38800698968698968
  | 14 => 0x80f78875b8008a58787f17f18788a580075b78880f800c386988003c89689688006986988009689683c8800698c38800968698698968
  | 15 => 0x7fb83c8a53788a583c7fb8057c475bc8875b7c4805a1c80074c5e48008b4698da069896826096874c800a1c8b48005e4698968698968
  | 16 => 0x7fe82a49abac49a82a7fe7fe82a49abac49a82a7fea1c3c88b4a1c3c88b4698da0698698da06988b43c8a1c8b43c8a1c968968968968
  | 17 => 0x7eb8cc53f800ac17348157eb8cc53f800ac17348155e4c3874c5e4c3874c9688006989688006988b43c8a1c8b43c8a1c698698968968
  | 18 => 0x8057c475bc8875b7c48058057c475bc8875b7c48055e48008b45e48008b49682609689682609688b48005e48b48005e4968968968968
  | 19 => 0x7f18788a580075b78880f80f78875b8008a58787f1800c386988003c89686988009689688006989683c8800698c38800968698698968
  | 20 => 0x7fa85449a800b667ac8067fa85449a800b667ac806a1c80074ca1c80074c6988009686988009688b48005e48b48005e4698698968968
  | 21 => 0x8027d6b66454b667d68027fe82a49abac49a82a7fe5e4c3874ca1c3c88b4968260968698da069874cc385e48b43c8a1c698968698968
  | 22 => 0x8067acb6680049a8547fa7fa85449a800b667ac8065e48008b4a1c80074c96880069869880096874c800a1c8b48005e4968698698968
  | 23 => 0x80779aac18dcac179a8077f986653f72453f8667f98003c8968800c38698698da06989682609689683c8800698c38800698968698968
  | _ => 0

def recover (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 12 j (recoverWord i) : ℤ) - 2048

def expression (c i j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 36, recover c t * (evaluate t i * evaluate t j)

def coefficient (c i j : ℕ) : ℤ :=
  if j = residueMap45.difference c i then 8640 else 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase45P1S0Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤65528)
    (value : {v : ℕ // v=(regionSpec45.evaluateLocal 1 0 u regionGeometry45P1S0 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec45.evaluateLocal 1 0 u regionGeometry45P1S0 d a h).withValue value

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
private noncomputable def lowerPiece : TargetPiece regionSpec45.width (regionSpec45.cell 1 0 false) 0 65528 :=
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
private noncomputable def upperPiece : TargetPiece regionSpec45.width (regionSpec45.cell 1 0 true) 0 65528 :=
  ((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join ((upper36864).join ((upper40960).join (upper45056))))).join ((((upper49152).join ((upper53248).join (upper57344))).join ((upper61440).join ((upper63488).join (upper64512)))).join (((upper65024).join ((upper65280).join (upper65408))).join ((upper65472).join ((upper65504).join (upper65520)))))

end Phase45P1S0Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_1_0_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 1 0 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 0 false Phase45P1S0Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_1_0_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 1 0 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 1 0 true Phase45P1S0Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue51_0_1_false : {v : ℕ // v=phaseCover bandLayout262144 104 32 217 uniformTable51.slope uniformTable51.budget uniformTable51.offset 0 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters51_correct 0 1 false)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue51_0_1_true : {v : ℕ // v=phaseCover bandLayout262144 104 32 217 uniformTable51.slope uniformTable51.budget uniformTable51.offset 0 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters51_correct 0 1 true)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T0 : AtomSource grid45 6 0 :=
  storeProjection grid45 CommonBands.hb0k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 0 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T64 : AtomSource grid45 6 64 :=
  storeProjection grid45 CommonBands.hb128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 64 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T128 : AtomSource grid45 6 128 :=
  storeProjection grid45 CommonBands.hb256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T192 : AtomSource grid45 6 192 :=
  storeProjection grid45 CommonBands.hb384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T256 : AtomSource grid45 6 256 :=
  storeProjection grid45 CommonBands.hb512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T320 : AtomSource grid45 6 320 :=
  storeProjection grid45 CommonBands.hb640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T384 : AtomSource grid45 6 384 :=
  storeProjection grid45 CommonBands.hb768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T448 : AtomSource grid45 6 448 :=
  storeProjection grid45 CommonBands.hb896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 448 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T512 : AtomSource grid45 6 512 :=
  storeProjection grid45 CommonBands.hb1024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T576 : AtomSource grid45 6 576 :=
  storeProjection grid45 CommonBands.hb1152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T640 : AtomSource grid45 6 640 :=
  storeProjection grid45 CommonBands.hb1280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T704 : AtomSource grid45 6 704 :=
  storeProjection grid45 CommonBands.hb1408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T768 : AtomSource grid45 6 768 :=
  storeProjection grid45 CommonBands.hb1536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T832 : AtomSource grid45 6 832 :=
  storeProjection grid45 CommonBands.hb1664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T896 : AtomSource grid45 6 896 :=
  storeProjection grid45 CommonBands.hb1792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T960 : AtomSource grid45 6 960 :=
  storeProjection grid45 CommonBands.hb1920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5120 : AtomSource grid45 6 5120 :=
  storeProjection grid45 CommonBands.hb10240k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5184 : AtomSource grid45 6 5184 :=
  storeProjection grid45 CommonBands.hb10368k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5248 : AtomSource grid45 6 5248 :=
  storeProjection grid45 CommonBands.hb10496k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5312 : AtomSource grid45 6 5312 :=
  storeProjection grid45 CommonBands.hb10624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5376 : AtomSource grid45 6 5376 :=
  storeProjection grid45 CommonBands.hb10752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5440 : AtomSource grid45 6 5440 :=
  storeProjection grid45 CommonBands.hb10880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5504 : AtomSource grid45 6 5504 :=
  storeProjection grid45 CommonBands.hb11008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5568 : AtomSource grid45 6 5568 :=
  storeProjection grid45 CommonBands.hb11136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5568 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6144 : AtomSource grid45 6 6144 :=
  storeProjection grid45 CommonBands.hb12288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6208 : AtomSource grid45 6 6208 :=
  storeProjection grid45 CommonBands.hb12416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6272 : AtomSource grid45 6 6272 :=
  storeProjection grid45 CommonBands.hb12544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6336 : AtomSource grid45 6 6336 :=
  storeProjection grid45 CommonBands.hb12672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6400 : AtomSource grid45 6 6400 :=
  storeProjection grid45 CommonBands.hb12800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6464 : AtomSource grid45 6 6464 :=
  storeProjection grid45 CommonBands.hb12928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6528 : AtomSource grid45 6 6528 :=
  storeProjection grid45 CommonBands.hb13056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6592 : AtomSource grid45 6 6592 :=
  storeProjection grid45 CommonBands.hb13184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6592 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6656 : AtomSource grid45 6 6656 :=
  storeProjection grid45 CommonBands.hb13312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6720 : AtomSource grid45 6 6720 :=
  storeProjection grid45 CommonBands.hb13440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6784 : AtomSource grid45 6 6784 :=
  storeProjection grid45 CommonBands.hb13568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6784 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6848 : AtomSource grid45 6 6848 :=
  storeProjection grid45 CommonBands.hb13696k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6912 : AtomSource grid45 6 6912 :=
  storeProjection grid45 CommonBands.hb13824k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6976 : AtomSource grid45 6 6976 :=
  storeProjection grid45 CommonBands.hb13952k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7040 : AtomSource grid45 6 7040 :=
  storeProjection grid45 CommonBands.hb14080k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7104 : AtomSource grid45 6 7104 :=
  storeProjection grid45 CommonBands.hb14208k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7104 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7168 : AtomSource grid45 6 7168 :=
  storeProjection grid45 CommonBands.hb14336k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7232 : AtomSource grid45 6 7232 :=
  storeProjection grid45 CommonBands.hb14464k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7296 : AtomSource grid45 6 7296 :=
  storeProjection grid45 CommonBands.hb14592k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7296 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7360 : AtomSource grid45 6 7360 :=
  storeProjection grid45 CommonBands.hb14720k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7424 : AtomSource grid45 6 7424 :=
  storeProjection grid45 CommonBands.hb14848k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7424 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7488 : AtomSource grid45 6 7488 :=
  storeProjection grid45 CommonBands.hb14976k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7488 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7552 : AtomSource grid45 6 7552 :=
  storeProjection grid45 CommonBands.hb15104k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7552 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7616 : AtomSource grid45 6 7616 :=
  storeProjection grid45 CommonBands.hb15232k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7616 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7680 : AtomSource grid45 6 7680 :=
  storeProjection grid45 CommonBands.hb15360k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7744 : AtomSource grid45 6 7744 :=
  storeProjection grid45 CommonBands.hb15488k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7744 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7808 : AtomSource grid45 6 7808 :=
  storeProjection grid45 CommonBands.hb15616k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7872 : AtomSource grid45 6 7872 :=
  storeProjection grid45 CommonBands.hb15744k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T7936 : AtomSource grid45 6 7936 :=
  storeProjection grid45 CommonBands.hb15872k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8000 : AtomSource grid45 6 8000 :=
  storeProjection grid45 CommonBands.hb16000k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8000 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8064 : AtomSource grid45 6 8064 :=
  storeProjection grid45 CommonBands.hb16128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8128 : AtomSource grid45 6 8128 :=
  storeProjection grid45 CommonBands.hb16256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8128 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8192 : AtomSource grid45 6 8192 :=
  storeProjection grid45 CommonBands.hb16384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8256 : AtomSource grid45 6 8256 :=
  storeProjection grid45 CommonBands.hb16512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8320 : AtomSource grid45 6 8320 :=
  storeProjection grid45 CommonBands.hb16640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8384 : AtomSource grid45 6 8384 :=
  storeProjection grid45 CommonBands.hb16768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8448 : AtomSource grid45 6 8448 :=
  storeProjection grid45 CommonBands.hb16896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8448 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8512 : AtomSource grid45 6 8512 :=
  storeProjection grid45 CommonBands.hb17024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8576 : AtomSource grid45 6 8576 :=
  storeProjection grid45 CommonBands.hb17152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8640 : AtomSource grid45 6 8640 :=
  storeProjection grid45 CommonBands.hb17280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8640 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8704 : AtomSource grid45 6 8704 :=
  storeProjection grid45 CommonBands.hb17408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8768 : AtomSource grid45 6 8768 :=
  storeProjection grid45 CommonBands.hb17536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8832 : AtomSource grid45 6 8832 :=
  storeProjection grid45 CommonBands.hb17664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8896 : AtomSource grid45 6 8896 :=
  storeProjection grid45 CommonBands.hb17792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T8960 : AtomSource grid45 6 8960 :=
  storeProjection grid45 CommonBands.hb17920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8960 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9024 : AtomSource grid45 6 9024 :=
  storeProjection grid45 CommonBands.hb18048k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9088 : AtomSource grid45 6 9088 :=
  storeProjection grid45 CommonBands.hb18176k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9088 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9152 : AtomSource grid45 6 9152 :=
  storeProjection grid45 CommonBands.hb18304k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9152 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9216 : AtomSource grid45 6 9216 :=
  storeProjection grid45 CommonBands.hb18432k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9280 : AtomSource grid45 6 9280 :=
  storeProjection grid45 CommonBands.hb18560k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9344 : AtomSource grid45 6 9344 :=
  storeProjection grid45 CommonBands.hb18688k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9408 : AtomSource grid45 6 9408 :=
  storeProjection grid45 CommonBands.hb18816k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9408 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9472 : AtomSource grid45 6 9472 :=
  storeProjection grid45 CommonBands.hb18944k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9472 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9536 : AtomSource grid45 6 9536 :=
  storeProjection grid45 CommonBands.hb19072k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9536 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9600 : AtomSource grid45 6 9600 :=
  storeProjection grid45 CommonBands.hb19200k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9600 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9664 : AtomSource grid45 6 9664 :=
  storeProjection grid45 CommonBands.hb19328k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9664 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9728 : AtomSource grid45 6 9728 :=
  storeProjection grid45 CommonBands.hb19456k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9728 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9792 : AtomSource grid45 6 9792 :=
  storeProjection grid45 CommonBands.hb19584k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9792 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9856 : AtomSource grid45 6 9856 :=
  storeProjection grid45 CommonBands.hb19712k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9856 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9920 : AtomSource grid45 6 9920 :=
  storeProjection grid45 CommonBands.hb19840k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9920 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T9984 : AtomSource grid45 6 9984 :=
  storeProjection grid45 CommonBands.hb19968k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9984 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10048 : AtomSource grid45 6 10048 :=
  storeProjection grid45 CommonBands.hb20096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10112 : AtomSource grid45 6 10112 :=
  storeProjection grid45 CommonBands.hb20224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10176 : AtomSource grid45 6 10176 :=
  storeProjection grid45 CommonBands.hb20352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10176 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1024 : AtomSource grid45 6 1024 :=
  storeProjection grid45 CommonBands.hb2048k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1088 : AtomSource grid45 6 1088 :=
  storeProjection grid45 CommonBands.hb2176k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1088 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1152 : AtomSource grid45 6 1152 :=
  storeProjection grid45 CommonBands.hb2304k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1152 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1216 : AtomSource grid45 6 1216 :=
  storeProjection grid45 CommonBands.hb2432k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1280 : AtomSource grid45 6 1280 :=
  storeProjection grid45 CommonBands.hb2560k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1344 : AtomSource grid45 6 1344 :=
  storeProjection grid45 CommonBands.hb2688k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1408 : AtomSource grid45 6 1408 :=
  storeProjection grid45 CommonBands.hb2816k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1408 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1472 : AtomSource grid45 6 1472 :=
  storeProjection grid45 CommonBands.hb2944k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1472 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10240 : AtomSource grid45 6 10240 :=
  storeProjection grid45 CommonBands.hb20480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10304 : AtomSource grid45 6 10304 :=
  storeProjection grid45 CommonBands.hb20608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10368 : AtomSource grid45 6 10368 :=
  storeProjection grid45 CommonBands.hb20736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10432 : AtomSource grid45 6 10432 :=
  storeProjection grid45 CommonBands.hb20864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10496 : AtomSource grid45 6 10496 :=
  storeProjection grid45 CommonBands.hb20992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10560 : AtomSource grid45 6 10560 :=
  storeProjection grid45 CommonBands.hb21120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10624 : AtomSource grid45 6 10624 :=
  storeProjection grid45 CommonBands.hb21248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10688 : AtomSource grid45 6 10688 :=
  storeProjection grid45 CommonBands.hb21376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10688 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10752 : AtomSource grid45 6 10752 :=
  storeProjection grid45 CommonBands.hb21504k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10816 : AtomSource grid45 6 10816 :=
  storeProjection grid45 CommonBands.hb21632k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10880 : AtomSource grid45 6 10880 :=
  storeProjection grid45 CommonBands.hb21760k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T10944 : AtomSource grid45 6 10944 :=
  storeProjection grid45 CommonBands.hb21888k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11008 : AtomSource grid45 6 11008 :=
  storeProjection grid45 CommonBands.hb22016k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11072 : AtomSource grid45 6 11072 :=
  storeProjection grid45 CommonBands.hb22144k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11136 : AtomSource grid45 6 11136 :=
  storeProjection grid45 CommonBands.hb22272k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11200 : AtomSource grid45 6 11200 :=
  storeProjection grid45 CommonBands.hb22400k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11200 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11776 : AtomSource grid45 6 11776 :=
  storeProjection grid45 CommonBands.hb23552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11840 : AtomSource grid45 6 11840 :=
  storeProjection grid45 CommonBands.hb23680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11904 : AtomSource grid45 6 11904 :=
  storeProjection grid45 CommonBands.hb23808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11968 : AtomSource grid45 6 11968 :=
  storeProjection grid45 CommonBands.hb23936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12032 : AtomSource grid45 6 12032 :=
  storeProjection grid45 CommonBands.hb24064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12096 : AtomSource grid45 6 12096 :=
  storeProjection grid45 CommonBands.hb24192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12160 : AtomSource grid45 6 12160 :=
  storeProjection grid45 CommonBands.hb24320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12224 : AtomSource grid45 6 12224 :=
  storeProjection grid45 CommonBands.hb24448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12288 : AtomSource grid45 6 12288 :=
  storeProjection grid45 CommonBands.hb24576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12352 : AtomSource grid45 6 12352 :=
  storeProjection grid45 CommonBands.hb24704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12416 : AtomSource grid45 6 12416 :=
  storeProjection grid45 CommonBands.hb24832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12480 : AtomSource grid45 6 12480 :=
  storeProjection grid45 CommonBands.hb24960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12544 : AtomSource grid45 6 12544 :=
  storeProjection grid45 CommonBands.hb25088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12608 : AtomSource grid45 6 12608 :=
  storeProjection grid45 CommonBands.hb25216k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12672 : AtomSource grid45 6 12672 :=
  storeProjection grid45 CommonBands.hb25344k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12736 : AtomSource grid45 6 12736 :=
  storeProjection grid45 CommonBands.hb25472k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12736 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12800 : AtomSource grid45 6 12800 :=
  storeProjection grid45 CommonBands.hb25600k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12864 : AtomSource grid45 6 12864 :=
  storeProjection grid45 CommonBands.hb25728k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12928 : AtomSource grid45 6 12928 :=
  storeProjection grid45 CommonBands.hb25856k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T12992 : AtomSource grid45 6 12992 :=
  storeProjection grid45 CommonBands.hb25984k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13056 : AtomSource grid45 6 13056 :=
  storeProjection grid45 CommonBands.hb26112k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13056 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13120 : AtomSource grid45 6 13120 :=
  storeProjection grid45 CommonBands.hb26240k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13184 : AtomSource grid45 6 13184 :=
  storeProjection grid45 CommonBands.hb26368k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13248 : AtomSource grid45 6 13248 :=
  storeProjection grid45 CommonBands.hb26496k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13248 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13312 : AtomSource grid45 6 13312 :=
  storeProjection grid45 CommonBands.hb26624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13376 : AtomSource grid45 6 13376 :=
  storeProjection grid45 CommonBands.hb26752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13440 : AtomSource grid45 6 13440 :=
  storeProjection grid45 CommonBands.hb26880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13504 : AtomSource grid45 6 13504 :=
  storeProjection grid45 CommonBands.hb27008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13568 : AtomSource grid45 6 13568 :=
  storeProjection grid45 CommonBands.hb27136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13568 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13632 : AtomSource grid45 6 13632 :=
  storeProjection grid45 CommonBands.hb27264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13696 : AtomSource grid45 6 13696 :=
  storeProjection grid45 CommonBands.hb27392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13760 : AtomSource grid45 6 13760 :=
  storeProjection grid45 CommonBands.hb27520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13760 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13824 : AtomSource grid45 6 13824 :=
  storeProjection grid45 CommonBands.hb27648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13888 : AtomSource grid45 6 13888 :=
  storeProjection grid45 CommonBands.hb27776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T13952 : AtomSource grid45 6 13952 :=
  storeProjection grid45 CommonBands.hb27904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14016 : AtomSource grid45 6 14016 :=
  storeProjection grid45 CommonBands.hb28032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14080 : AtomSource grid45 6 14080 :=
  storeProjection grid45 CommonBands.hb28160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14080 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14144 : AtomSource grid45 6 14144 :=
  storeProjection grid45 CommonBands.hb28288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14208 : AtomSource grid45 6 14208 :=
  storeProjection grid45 CommonBands.hb28416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14272 : AtomSource grid45 6 14272 :=
  storeProjection grid45 CommonBands.hb28544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14272 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14336 : AtomSource grid45 6 14336 :=
  storeProjection grid45 CommonBands.hb28672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14400 : AtomSource grid45 6 14400 :=
  storeProjection grid45 CommonBands.hb28800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14464 : AtomSource grid45 6 14464 :=
  storeProjection grid45 CommonBands.hb28928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14528 : AtomSource grid45 6 14528 :=
  storeProjection grid45 CommonBands.hb29056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14592 : AtomSource grid45 6 14592 :=
  storeProjection grid45 CommonBands.hb29184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14656 : AtomSource grid45 6 14656 :=
  storeProjection grid45 CommonBands.hb29312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14720 : AtomSource grid45 6 14720 :=
  storeProjection grid45 CommonBands.hb29440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14784 : AtomSource grid45 6 14784 :=
  storeProjection grid45 CommonBands.hb29568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14784 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14848 : AtomSource grid45 6 14848 :=
  storeProjection grid45 CommonBands.hb29696k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14912 : AtomSource grid45 6 14912 :=
  storeProjection grid45 CommonBands.hb29824k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T14976 : AtomSource grid45 6 14976 :=
  storeProjection grid45 CommonBands.hb29952k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15040 : AtomSource grid45 6 15040 :=
  storeProjection grid45 CommonBands.hb30080k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15104 : AtomSource grid45 6 15104 :=
  storeProjection grid45 CommonBands.hb30208k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15168 : AtomSource grid45 6 15168 :=
  storeProjection grid45 CommonBands.hb30336k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15232 : AtomSource grid45 6 15232 :=
  storeProjection grid45 CommonBands.hb30464k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15296 : AtomSource grid45 6 15296 :=
  storeProjection grid45 CommonBands.hb30592k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15296 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1536 : AtomSource grid45 6 1536 :=
  storeProjection grid45 CommonBands.hb3072k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1536 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1600 : AtomSource grid45 6 1600 :=
  storeProjection grid45 CommonBands.hb3200k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1600 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1664 : AtomSource grid45 6 1664 :=
  storeProjection grid45 CommonBands.hb3328k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1664 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1728 : AtomSource grid45 6 1728 :=
  storeProjection grid45 CommonBands.hb3456k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1728 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1792 : AtomSource grid45 6 1792 :=
  storeProjection grid45 CommonBands.hb3584k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1792 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1856 : AtomSource grid45 6 1856 :=
  storeProjection grid45 CommonBands.hb3712k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1856 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1920 : AtomSource grid45 6 1920 :=
  storeProjection grid45 CommonBands.hb3840k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1920 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T1984 : AtomSource grid45 6 1984 :=
  storeProjection grid45 CommonBands.hb3968k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1984 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15776 : AtomSource grid45 5 15776 :=
  storeProjection grid45 CommonBands.hb31552k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15808 : AtomSource grid45 5 15808 :=
  storeProjection grid45 CommonBands.hb31616k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15840 : AtomSource grid45 5 15840 :=
  storeProjection grid45 CommonBands.hb31680k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15872 : AtomSource grid45 5 15872 :=
  storeProjection grid45 CommonBands.hb31744k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15904 : AtomSource grid45 5 15904 :=
  storeProjection grid45 CommonBands.hb31808k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15936 : AtomSource grid45 5 15936 :=
  storeProjection grid45 CommonBands.hb31872k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15968 : AtomSource grid45 5 15968 :=
  storeProjection grid45 CommonBands.hb31936k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16000 : AtomSource grid45 5 16000 :=
  storeProjection grid45 CommonBands.hb32000k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16000 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16032 : AtomSource grid45 5 16032 :=
  storeProjection grid45 CommonBands.hb32064k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16064 : AtomSource grid45 5 16064 :=
  storeProjection grid45 CommonBands.hb32128k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16096 : AtomSource grid45 5 16096 :=
  storeProjection grid45 CommonBands.hb32192k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16128 : AtomSource grid45 5 16128 :=
  storeProjection grid45 CommonBands.hb32256k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16160 : AtomSource grid45 5 16160 :=
  storeProjection grid45 CommonBands.hb32320k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16192 : AtomSource grid45 5 16192 :=
  storeProjection grid45 CommonBands.hb32384k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16224 : AtomSource grid45 5 16224 :=
  storeProjection grid45 CommonBands.hb32448k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16256 : AtomSource grid45 5 16256 :=
  storeProjection grid45 CommonBands.hb32512k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16256 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16288 : AtomSource grid45 5 16288 :=
  storeProjection grid45 CommonBands.hb32576k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16320 : AtomSource grid45 5 16320 :=
  storeProjection grid45 CommonBands.hb32640k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16352 : AtomSource grid45 5 16352 :=
  storeProjection grid45 CommonBands.hb32704k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16384 : AtomSource grid45 4 16384 :=
  storeProjection grid45 CommonBands.hb32768k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16400 : AtomSource grid45 4 16400 :=
  storeProjection grid45 CommonBands.hb32800k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16416 : AtomSource grid45 4 16416 :=
  storeProjection grid45 CommonBands.hb32832k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16432 : AtomSource grid45 4 16432 :=
  storeProjection grid45 CommonBands.hb32864k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16448 : AtomSource grid45 4 16448 :=
  storeProjection grid45 CommonBands.hb32896k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16448 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16464 : AtomSource grid45 4 16464 :=
  storeProjection grid45 CommonBands.hb32928k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16480 : AtomSource grid45 4 16480 :=
  storeProjection grid45 CommonBands.hb32960k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16496 : AtomSource grid45 4 16496 :=
  storeProjection grid45 CommonBands.hb32992k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16512 : AtomSource grid45 4 16512 :=
  storeProjection grid45 CommonBands.hb33024k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16528 : AtomSource grid45 4 16528 :=
  storeProjection grid45 CommonBands.hb33056k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16544 : AtomSource grid45 4 16544 :=
  storeProjection grid45 CommonBands.hb33088k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16560 : AtomSource grid45 4 16560 :=
  storeProjection grid45 CommonBands.hb33120k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16576 : AtomSource grid45 4 16576 :=
  storeProjection grid45 CommonBands.hb33152k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16576 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16592 : AtomSource grid45 4 16592 :=
  storeProjection grid45 CommonBands.hb33184k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16608 : AtomSource grid45 4 16608 :=
  storeProjection grid45 CommonBands.hb33216k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16624 : AtomSource grid45 4 16624 :=
  storeProjection grid45 CommonBands.hb33248k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16640 : AtomSource grid45 4 16640 :=
  storeProjection grid45 CommonBands.hb33280k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16656 : AtomSource grid45 4 16656 :=
  storeProjection grid45 CommonBands.hb33312k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16672 : AtomSource grid45 4 16672 :=
  storeProjection grid45 CommonBands.hb33344k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16688 : AtomSource grid45 4 16688 :=
  storeProjection grid45 CommonBands.hb33376k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16688 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16704 : AtomSource grid45 4 16704 :=
  storeProjection grid45 CommonBands.hb33408k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16704 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16720 : AtomSource grid45 4 16720 :=
  storeProjection grid45 CommonBands.hb33440k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16736 : AtomSource grid45 4 16736 :=
  storeProjection grid45 CommonBands.hb33472k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16736 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16752 : AtomSource grid45 4 16752 :=
  storeProjection grid45 CommonBands.hb33504k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16768 : AtomSource grid45 4 16768 :=
  storeProjection grid45 CommonBands.hb33536k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16784 : AtomSource grid45 4 16784 :=
  storeProjection grid45 CommonBands.hb33568k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16784 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16800 : AtomSource grid45 4 16800 :=
  storeProjection grid45 CommonBands.hb33600k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16816 : AtomSource grid45 4 16816 :=
  storeProjection grid45 CommonBands.hb33632k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16832 : AtomSource grid45 4 16832 :=
  storeProjection grid45 CommonBands.hb33664k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16832 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16976 : AtomSource grid45 4 16976 :=
  storeProjection grid45 CommonBands.hb33952k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16992 : AtomSource grid45 4 16992 :=
  storeProjection grid45 CommonBands.hb33984k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17008 : AtomSource grid45 4 17008 :=
  storeProjection grid45 CommonBands.hb34016k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17024 : AtomSource grid45 4 17024 :=
  storeProjection grid45 CommonBands.hb34048k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17040 : AtomSource grid45 4 17040 :=
  storeProjection grid45 CommonBands.hb34080k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17056 : AtomSource grid45 4 17056 :=
  storeProjection grid45 CommonBands.hb34112k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17056 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17072 : AtomSource grid45 4 17072 :=
  storeProjection grid45 CommonBands.hb34144k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17088 : AtomSource grid45 4 17088 :=
  storeProjection grid45 CommonBands.hb34176k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17088 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17104 : AtomSource grid45 3 17104 :=
  storeProjection grid45 CommonBands.hb34208k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17112 : AtomSource grid45 3 17112 :=
  storeProjection grid45 CommonBands.hb34224k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17120 : AtomSource grid45 3 17120 :=
  storeProjection grid45 CommonBands.hb34240k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17128 : AtomSource grid45 3 17128 :=
  storeProjection grid45 CommonBands.hb34256k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17136 : AtomSource grid45 3 17136 :=
  storeProjection grid45 CommonBands.hb34272k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17144 : AtomSource grid45 3 17144 :=
  storeProjection grid45 CommonBands.hb34288k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17152 : AtomSource grid45 3 17152 :=
  storeProjection grid45 CommonBands.hb34304k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17152 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17160 : AtomSource grid45 3 17160 :=
  storeProjection grid45 CommonBands.hb34320k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17160 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2048 : AtomSource grid45 6 2048 :=
  storeProjection grid45 CommonBands.hb4096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2112 : AtomSource grid45 6 2112 :=
  storeProjection grid45 CommonBands.hb4224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2176 : AtomSource grid45 6 2176 :=
  storeProjection grid45 CommonBands.hb4352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2240 : AtomSource grid45 6 2240 :=
  storeProjection grid45 CommonBands.hb4480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2304 : AtomSource grid45 6 2304 :=
  storeProjection grid45 CommonBands.hb4608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2368 : AtomSource grid45 6 2368 :=
  storeProjection grid45 CommonBands.hb4736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2432 : AtomSource grid45 6 2432 :=
  storeProjection grid45 CommonBands.hb4864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2496 : AtomSource grid45 6 2496 :=
  storeProjection grid45 CommonBands.hb4992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2496 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17168 : AtomSource grid45 3 17168 :=
  storeProjection grid45 CommonBands.hb34336k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17176 : AtomSource grid45 3 17176 :=
  storeProjection grid45 CommonBands.hb34352k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17184 : AtomSource grid45 3 17184 :=
  storeProjection grid45 CommonBands.hb34368k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17192 : AtomSource grid45 3 17192 :=
  storeProjection grid45 CommonBands.hb34384k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17200 : AtomSource grid45 3 17200 :=
  storeProjection grid45 CommonBands.hb34400k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17208 : AtomSource grid45 3 17208 :=
  storeProjection grid45 CommonBands.hb34416k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17216 : AtomSource grid45 3 17216 :=
  storeProjection grid45 CommonBands.hb34432k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17224 : AtomSource grid45 3 17224 :=
  storeProjection grid45 CommonBands.hb34448k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17232 : AtomSource grid45 3 17232 :=
  storeProjection grid45 CommonBands.hb34464k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17240 : AtomSource grid45 3 17240 :=
  storeProjection grid45 CommonBands.hb34480k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17248 : AtomSource grid45 3 17248 :=
  storeProjection grid45 CommonBands.hb34496k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17256 : AtomSource grid45 3 17256 :=
  storeProjection grid45 CommonBands.hb34512k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17264 : AtomSource grid45 3 17264 :=
  storeProjection grid45 CommonBands.hb34528k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17272 : AtomSource grid45 3 17272 :=
  storeProjection grid45 CommonBands.hb34544k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17280 : AtomSource grid45 3 17280 :=
  storeProjection grid45 CommonBands.hb34560k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17288 : AtomSource grid45 3 17288 :=
  storeProjection grid45 CommonBands.hb34576k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17288 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17296 : AtomSource grid45 3 17296 :=
  storeProjection grid45 CommonBands.hb34592k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17296 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17304 : AtomSource grid45 3 17304 :=
  storeProjection grid45 CommonBands.hb34608k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17312 : AtomSource grid45 3 17312 :=
  storeProjection grid45 CommonBands.hb34624k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17320 : AtomSource grid45 3 17320 :=
  storeProjection grid45 CommonBands.hb34640k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17328 : AtomSource grid45 3 17328 :=
  storeProjection grid45 CommonBands.hb34656k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17336 : AtomSource grid45 3 17336 :=
  storeProjection grid45 CommonBands.hb34672k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17344 : AtomSource grid45 3 17344 :=
  storeProjection grid45 CommonBands.hb34688k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17352 : AtomSource grid45 3 17352 :=
  storeProjection grid45 CommonBands.hb34704k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17352 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17360 : AtomSource grid45 3 17360 :=
  storeProjection grid45 CommonBands.hb34720k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T17368 : AtomSource grid45 1 17368 :=
  storeProjection grid45 CommonBands.hb34736k2 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17368 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2560 : AtomSource grid45 6 2560 :=
  storeProjection grid45 CommonBands.hb5120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2624 : AtomSource grid45 6 2624 :=
  storeProjection grid45 CommonBands.hb5248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2688 : AtomSource grid45 6 2688 :=
  storeProjection grid45 CommonBands.hb5376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2688 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2752 : AtomSource grid45 6 2752 :=
  storeProjection grid45 CommonBands.hb5504k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2816 : AtomSource grid45 6 2816 :=
  storeProjection grid45 CommonBands.hb5632k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2880 : AtomSource grid45 6 2880 :=
  storeProjection grid45 CommonBands.hb5760k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T2944 : AtomSource grid45 6 2944 :=
  storeProjection grid45 CommonBands.hb5888k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3008 : AtomSource grid45 6 3008 :=
  storeProjection grid45 CommonBands.hb6016k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3008 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3072 : AtomSource grid45 6 3072 :=
  storeProjection grid45 CommonBands.hb6144k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3136 : AtomSource grid45 6 3136 :=
  storeProjection grid45 CommonBands.hb6272k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3200 : AtomSource grid45 6 3200 :=
  storeProjection grid45 CommonBands.hb6400k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3264 : AtomSource grid45 6 3264 :=
  storeProjection grid45 CommonBands.hb6528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3328 : AtomSource grid45 6 3328 :=
  storeProjection grid45 CommonBands.hb6656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3392 : AtomSource grid45 6 3392 :=
  storeProjection grid45 CommonBands.hb6784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3456 : AtomSource grid45 6 3456 :=
  storeProjection grid45 CommonBands.hb6912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3520 : AtomSource grid45 6 3520 :=
  storeProjection grid45 CommonBands.hb7040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3520 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3584 : AtomSource grid45 6 3584 :=
  storeProjection grid45 CommonBands.hb7168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3648 : AtomSource grid45 6 3648 :=
  storeProjection grid45 CommonBands.hb7296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3712 : AtomSource grid45 6 3712 :=
  storeProjection grid45 CommonBands.hb7424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3712 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3776 : AtomSource grid45 6 3776 :=
  storeProjection grid45 CommonBands.hb7552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3840 : AtomSource grid45 6 3840 :=
  storeProjection grid45 CommonBands.hb7680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3904 : AtomSource grid45 6 3904 :=
  storeProjection grid45 CommonBands.hb7808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T3968 : AtomSource grid45 6 3968 :=
  storeProjection grid45 CommonBands.hb7936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4032 : AtomSource grid45 6 4032 :=
  storeProjection grid45 CommonBands.hb8064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4032 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4096 : AtomSource grid45 6 4096 :=
  storeProjection grid45 CommonBands.hb8192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4160 : AtomSource grid45 6 4160 :=
  storeProjection grid45 CommonBands.hb8320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4224 : AtomSource grid45 6 4224 :=
  storeProjection grid45 CommonBands.hb8448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4288 : AtomSource grid45 6 4288 :=
  storeProjection grid45 CommonBands.hb8576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4352 : AtomSource grid45 6 4352 :=
  storeProjection grid45 CommonBands.hb8704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4416 : AtomSource grid45 6 4416 :=
  storeProjection grid45 CommonBands.hb8832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4480 : AtomSource grid45 6 4480 :=
  storeProjection grid45 CommonBands.hb8960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4544 : AtomSource grid45 6 4544 :=
  storeProjection grid45 CommonBands.hb9088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4544 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4608 : AtomSource grid45 6 4608 :=
  storeProjection grid45 CommonBands.hb9216k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4672 : AtomSource grid45 6 4672 :=
  storeProjection grid45 CommonBands.hb9344k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4736 : AtomSource grid45 6 4736 :=
  storeProjection grid45 CommonBands.hb9472k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4736 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4800 : AtomSource grid45 6 4800 :=
  storeProjection grid45 CommonBands.hb9600k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4864 : AtomSource grid45 6 4864 :=
  storeProjection grid45 CommonBands.hb9728k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4928 : AtomSource grid45 6 4928 :=
  storeProjection grid45 CommonBands.hb9856k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T4992 : AtomSource grid45 6 4992 :=
  storeProjection grid45 CommonBands.hb9984k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5056 : AtomSource grid45 6 5056 :=
  storeProjection grid45 CommonBands.hb10112k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5056 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry45P0S0 : regionSpec45.fullGeometry 0 0 :=
  RegionSpec.atZero columns262144P0S0T0N65528

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry45P1S2 : regionSpec45.fullGeometry 1 2 :=
  geo262144_1_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis18Certificate : PLift (∀ i j : Fin 24, expression 18 i.val j.val = coefficient 18 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis18 : ∀ i j : Fin 24, expression 18 i.val j.val = coefficient 18 i.val j.val := basis18Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic45
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def columnSegment45T0D9 : AtomSource grid45 9 0 :=
  (sourceJoin (sourceJoin (sourceJoin published45T0 published45T64) (sourceJoin published45T128 published45T192)) (sourceJoin (sourceJoin published45T256 published45T320) (sourceJoin published45T384 published45T448)))

noncomputable def columnSegment45T512D9 : AtomSource grid45 9 512 :=
  (sourceJoin (sourceJoin (sourceJoin published45T512 published45T576) (sourceJoin published45T640 published45T704)) (sourceJoin (sourceJoin published45T768 published45T832) (sourceJoin published45T896 published45T960)))

noncomputable def columnSegment45T0D10 : AtomSource grid45 10 0 :=
  (sourceJoin columnSegment45T0D9 columnSegment45T512D9)

noncomputable def columnSegment45T1024D9 : AtomSource grid45 9 1024 :=
  (sourceJoin (sourceJoin (sourceJoin published45T1024 published45T1088) (sourceJoin published45T1152 published45T1216)) (sourceJoin (sourceJoin published45T1280 published45T1344) (sourceJoin published45T1408 published45T1472)))

noncomputable def columnSegment45T1536D9 : AtomSource grid45 9 1536 :=
  (sourceJoin (sourceJoin (sourceJoin published45T1536 published45T1600) (sourceJoin published45T1664 published45T1728)) (sourceJoin (sourceJoin published45T1792 published45T1856) (sourceJoin published45T1920 published45T1984)))

noncomputable def columnSegment45T1024D10 : AtomSource grid45 10 1024 :=
  (sourceJoin columnSegment45T1024D9 columnSegment45T1536D9)

noncomputable def columnSegment45T0D11 : AtomSource grid45 11 0 :=
  (sourceJoin columnSegment45T0D10 columnSegment45T1024D10)

noncomputable def columnSegment45T2048D9 : AtomSource grid45 9 2048 :=
  (sourceJoin (sourceJoin (sourceJoin published45T2048 published45T2112) (sourceJoin published45T2176 published45T2240)) (sourceJoin (sourceJoin published45T2304 published45T2368) (sourceJoin published45T2432 published45T2496)))

noncomputable def columnSegment45T2560D9 : AtomSource grid45 9 2560 :=
  (sourceJoin (sourceJoin (sourceJoin published45T2560 published45T2624) (sourceJoin published45T2688 published45T2752)) (sourceJoin (sourceJoin published45T2816 published45T2880) (sourceJoin published45T2944 published45T3008)))

noncomputable def columnSegment45T2048D10 : AtomSource grid45 10 2048 :=
  (sourceJoin columnSegment45T2048D9 columnSegment45T2560D9)

noncomputable def columnSegment45T3072D9 : AtomSource grid45 9 3072 :=
  (sourceJoin (sourceJoin (sourceJoin published45T3072 published45T3136) (sourceJoin published45T3200 published45T3264)) (sourceJoin (sourceJoin published45T3328 published45T3392) (sourceJoin published45T3456 published45T3520)))

noncomputable def columnSegment45T3584D9 : AtomSource grid45 9 3584 :=
  (sourceJoin (sourceJoin (sourceJoin published45T3584 published45T3648) (sourceJoin published45T3712 published45T3776)) (sourceJoin (sourceJoin published45T3840 published45T3904) (sourceJoin published45T3968 published45T4032)))

noncomputable def columnSegment45T3072D10 : AtomSource grid45 10 3072 :=
  (sourceJoin columnSegment45T3072D9 columnSegment45T3584D9)

noncomputable def columnSegment45T2048D11 : AtomSource grid45 11 2048 :=
  (sourceJoin columnSegment45T2048D10 columnSegment45T3072D10)

noncomputable def columnSegment45T0D12 : AtomSource grid45 12 0 :=
  (sourceJoin columnSegment45T0D11 columnSegment45T2048D11)

noncomputable def columnSegment45T4096D9 : AtomSource grid45 9 4096 :=
  (sourceJoin (sourceJoin (sourceJoin published45T4096 published45T4160) (sourceJoin published45T4224 published45T4288)) (sourceJoin (sourceJoin published45T4352 published45T4416) (sourceJoin published45T4480 published45T4544)))

noncomputable def columnSegment45T4608D9 : AtomSource grid45 9 4608 :=
  (sourceJoin (sourceJoin (sourceJoin published45T4608 published45T4672) (sourceJoin published45T4736 published45T4800)) (sourceJoin (sourceJoin published45T4864 published45T4928) (sourceJoin published45T4992 published45T5056)))

noncomputable def columnSegment45T4096D10 : AtomSource grid45 10 4096 :=
  (sourceJoin columnSegment45T4096D9 columnSegment45T4608D9)

noncomputable def columnSegment45T5120D9 : AtomSource grid45 9 5120 :=
  (sourceJoin (sourceJoin (sourceJoin published45T5120 published45T5184) (sourceJoin published45T5248 published45T5312)) (sourceJoin (sourceJoin published45T5376 published45T5440) (sourceJoin published45T5504 published45T5568)))

noncomputable def columnSegment45T5632D9 : AtomSource grid45 9 5632 :=
  (sourceJoin (sourceJoin (sourceJoin published45T5632 published45T5696) (sourceJoin published45T5760 published45T5824)) (sourceJoin (sourceJoin published45T5888 published45T5952) (sourceJoin published45T6016 published45T6080)))

noncomputable def columnSegment45T5120D10 : AtomSource grid45 10 5120 :=
  (sourceJoin columnSegment45T5120D9 columnSegment45T5632D9)

noncomputable def columnSegment45T4096D11 : AtomSource grid45 11 4096 :=
  (sourceJoin columnSegment45T4096D10 columnSegment45T5120D10)

noncomputable def columnSegment45T6144D9 : AtomSource grid45 9 6144 :=
  (sourceJoin (sourceJoin (sourceJoin published45T6144 published45T6208) (sourceJoin published45T6272 published45T6336)) (sourceJoin (sourceJoin published45T6400 published45T6464) (sourceJoin published45T6528 published45T6592)))

noncomputable def columnSegment45T6656D9 : AtomSource grid45 9 6656 :=
  (sourceJoin (sourceJoin (sourceJoin published45T6656 published45T6720) (sourceJoin published45T6784 published45T6848)) (sourceJoin (sourceJoin published45T6912 published45T6976) (sourceJoin published45T7040 published45T7104)))

noncomputable def columnSegment45T6144D10 : AtomSource grid45 10 6144 :=
  (sourceJoin columnSegment45T6144D9 columnSegment45T6656D9)

noncomputable def columnSegment45T7168D9 : AtomSource grid45 9 7168 :=
  (sourceJoin (sourceJoin (sourceJoin published45T7168 published45T7232) (sourceJoin published45T7296 published45T7360)) (sourceJoin (sourceJoin published45T7424 published45T7488) (sourceJoin published45T7552 published45T7616)))

noncomputable def columnSegment45T7680D9 : AtomSource grid45 9 7680 :=
  (sourceJoin (sourceJoin (sourceJoin published45T7680 published45T7744) (sourceJoin published45T7808 published45T7872)) (sourceJoin (sourceJoin published45T7936 published45T8000) (sourceJoin published45T8064 published45T8128)))

noncomputable def columnSegment45T7168D10 : AtomSource grid45 10 7168 :=
  (sourceJoin columnSegment45T7168D9 columnSegment45T7680D9)

noncomputable def columnSegment45T6144D11 : AtomSource grid45 11 6144 :=
  (sourceJoin columnSegment45T6144D10 columnSegment45T7168D10)

noncomputable def columnSegment45T4096D12 : AtomSource grid45 12 4096 :=
  (sourceJoin columnSegment45T4096D11 columnSegment45T6144D11)

noncomputable def columnSegment45T0D13 : AtomSource grid45 13 0 :=
  (sourceJoin columnSegment45T0D12 columnSegment45T4096D12)

noncomputable def columnSegment45T8192D9 : AtomSource grid45 9 8192 :=
  (sourceJoin (sourceJoin (sourceJoin published45T8192 published45T8256) (sourceJoin published45T8320 published45T8384)) (sourceJoin (sourceJoin published45T8448 published45T8512) (sourceJoin published45T8576 published45T8640)))

noncomputable def columnSegment45T8704D9 : AtomSource grid45 9 8704 :=
  (sourceJoin (sourceJoin (sourceJoin published45T8704 published45T8768) (sourceJoin published45T8832 published45T8896)) (sourceJoin (sourceJoin published45T8960 published45T9024) (sourceJoin published45T9088 published45T9152)))

noncomputable def columnSegment45T8192D10 : AtomSource grid45 10 8192 :=
  (sourceJoin columnSegment45T8192D9 columnSegment45T8704D9)

noncomputable def columnSegment45T9216D9 : AtomSource grid45 9 9216 :=
  (sourceJoin (sourceJoin (sourceJoin published45T9216 published45T9280) (sourceJoin published45T9344 published45T9408)) (sourceJoin (sourceJoin published45T9472 published45T9536) (sourceJoin published45T9600 published45T9664)))

noncomputable def columnSegment45T9728D9 : AtomSource grid45 9 9728 :=
  (sourceJoin (sourceJoin (sourceJoin published45T9728 published45T9792) (sourceJoin published45T9856 published45T9920)) (sourceJoin (sourceJoin published45T9984 published45T10048) (sourceJoin published45T10112 published45T10176)))

noncomputable def columnSegment45T9216D10 : AtomSource grid45 10 9216 :=
  (sourceJoin columnSegment45T9216D9 columnSegment45T9728D9)

noncomputable def columnSegment45T8192D11 : AtomSource grid45 11 8192 :=
  (sourceJoin columnSegment45T8192D10 columnSegment45T9216D10)

noncomputable def columnSegment45T10240D9 : AtomSource grid45 9 10240 :=
  (sourceJoin (sourceJoin (sourceJoin published45T10240 published45T10304) (sourceJoin published45T10368 published45T10432)) (sourceJoin (sourceJoin published45T10496 published45T10560) (sourceJoin published45T10624 published45T10688)))

noncomputable def columnSegment45T10752D9 : AtomSource grid45 9 10752 :=
  (sourceJoin (sourceJoin (sourceJoin published45T10752 published45T10816) (sourceJoin published45T10880 published45T10944)) (sourceJoin (sourceJoin published45T11008 published45T11072) (sourceJoin published45T11136 published45T11200)))

noncomputable def columnSegment45T10240D10 : AtomSource grid45 10 10240 :=
  (sourceJoin columnSegment45T10240D9 columnSegment45T10752D9)

noncomputable def columnSegment45T11264D9 : AtomSource grid45 9 11264 :=
  (sourceJoin (sourceJoin (sourceJoin published45T11264 published45T11328) (sourceJoin published45T11392 published45T11456)) (sourceJoin (sourceJoin published45T11520 published45T11584) (sourceJoin published45T11648 published45T11712)))

noncomputable def columnSegment45T11776D9 : AtomSource grid45 9 11776 :=
  (sourceJoin (sourceJoin (sourceJoin published45T11776 published45T11840) (sourceJoin published45T11904 published45T11968)) (sourceJoin (sourceJoin published45T12032 published45T12096) (sourceJoin published45T12160 published45T12224)))

noncomputable def columnSegment45T11264D10 : AtomSource grid45 10 11264 :=
  (sourceJoin columnSegment45T11264D9 columnSegment45T11776D9)

noncomputable def columnSegment45T10240D11 : AtomSource grid45 11 10240 :=
  (sourceJoin columnSegment45T10240D10 columnSegment45T11264D10)

noncomputable def columnSegment45T8192D12 : AtomSource grid45 12 8192 :=
  (sourceJoin columnSegment45T8192D11 columnSegment45T10240D11)

noncomputable def columnSegment45T12288D9 : AtomSource grid45 9 12288 :=
  (sourceJoin (sourceJoin (sourceJoin published45T12288 published45T12352) (sourceJoin published45T12416 published45T12480)) (sourceJoin (sourceJoin published45T12544 published45T12608) (sourceJoin published45T12672 published45T12736)))

noncomputable def columnSegment45T12800D9 : AtomSource grid45 9 12800 :=
  (sourceJoin (sourceJoin (sourceJoin published45T12800 published45T12864) (sourceJoin published45T12928 published45T12992)) (sourceJoin (sourceJoin published45T13056 published45T13120) (sourceJoin published45T13184 published45T13248)))

noncomputable def columnSegment45T12288D10 : AtomSource grid45 10 12288 :=
  (sourceJoin columnSegment45T12288D9 columnSegment45T12800D9)

noncomputable def columnSegment45T13312D9 : AtomSource grid45 9 13312 :=
  (sourceJoin (sourceJoin (sourceJoin published45T13312 published45T13376) (sourceJoin published45T13440 published45T13504)) (sourceJoin (sourceJoin published45T13568 published45T13632) (sourceJoin published45T13696 published45T13760)))

noncomputable def columnSegment45T13824D9 : AtomSource grid45 9 13824 :=
  (sourceJoin (sourceJoin (sourceJoin published45T13824 published45T13888) (sourceJoin published45T13952 published45T14016)) (sourceJoin (sourceJoin published45T14080 published45T14144) (sourceJoin published45T14208 published45T14272)))

noncomputable def columnSegment45T13312D10 : AtomSource grid45 10 13312 :=
  (sourceJoin columnSegment45T13312D9 columnSegment45T13824D9)

noncomputable def columnSegment45T12288D11 : AtomSource grid45 11 12288 :=
  (sourceJoin columnSegment45T12288D10 columnSegment45T13312D10)

noncomputable def columnSegment45T14336D9 : AtomSource grid45 9 14336 :=
  (sourceJoin (sourceJoin (sourceJoin published45T14336 published45T14400) (sourceJoin published45T14464 published45T14528)) (sourceJoin (sourceJoin published45T14592 published45T14656) (sourceJoin published45T14720 published45T14784)))

noncomputable def columnSegment45T14848D9 : AtomSource grid45 9 14848 :=
  (sourceJoin (sourceJoin (sourceJoin published45T14848 published45T14912) (sourceJoin published45T14976 published45T15040)) (sourceJoin (sourceJoin published45T15104 published45T15168) (sourceJoin published45T15232 published45T15296)))

noncomputable def columnSegment45T14336D10 : AtomSource grid45 10 14336 :=
  (sourceJoin columnSegment45T14336D9 columnSegment45T14848D9)

noncomputable def columnSegment45T15360D9 : AtomSource grid45 9 15360 :=
  (sourceJoin (sourceJoin (sourceJoin published45T15360 published45T15424) (sourceJoin published45T15488 published45T15552)) (sourceJoin (sourceJoin published45T15616 (sourceJoin published45T15680 published45T15712)) (sourceJoin (sourceJoin published45T15744 published45T15776) (sourceJoin published45T15808 published45T15840))))

noncomputable def columnSegment45T15872D9 : AtomSource grid45 9 15872 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin published45T15872 published45T15904) (sourceJoin published45T15936 published45T15968)) (sourceJoin (sourceJoin published45T16000 published45T16032) (sourceJoin published45T16064 published45T16096))) (sourceJoin (sourceJoin (sourceJoin published45T16128 published45T16160) (sourceJoin published45T16192 published45T16224)) (sourceJoin (sourceJoin published45T16256 published45T16288) (sourceJoin published45T16320 published45T16352))))

noncomputable def columnSegment45T15360D10 : AtomSource grid45 10 15360 :=
  (sourceJoin columnSegment45T15360D9 columnSegment45T15872D9)

noncomputable def columnSegment45T14336D11 : AtomSource grid45 11 14336 :=
  (sourceJoin columnSegment45T14336D10 columnSegment45T15360D10)

noncomputable def columnSegment45T12288D12 : AtomSource grid45 12 12288 :=
  (sourceJoin columnSegment45T12288D11 columnSegment45T14336D11)

noncomputable def columnSegment45T8192D13 : AtomSource grid45 13 8192 :=
  (sourceJoin columnSegment45T8192D12 columnSegment45T12288D12)

noncomputable def columnSegment45T0D14 : AtomSource grid45 14 0 :=
  (sourceJoin columnSegment45T0D13 columnSegment45T8192D13)

noncomputable def columnSegment45T16384D9 : AtomSource grid45 9 16384 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published45T16384 published45T16400) (sourceJoin published45T16416 published45T16432)) (sourceJoin (sourceJoin published45T16448 published45T16464) (sourceJoin published45T16480 published45T16496))) (sourceJoin (sourceJoin (sourceJoin published45T16512 published45T16528) (sourceJoin published45T16544 published45T16560)) (sourceJoin (sourceJoin published45T16576 published45T16592) (sourceJoin published45T16608 published45T16624)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published45T16640 published45T16656) (sourceJoin published45T16672 published45T16688)) (sourceJoin (sourceJoin published45T16704 published45T16720) (sourceJoin published45T16736 published45T16752))) (sourceJoin (sourceJoin (sourceJoin published45T16768 published45T16784) (sourceJoin published45T16800 published45T16816)) (sourceJoin (sourceJoin published45T16832 published45T16848) (sourceJoin published45T16864 published45T16880)))))

noncomputable def columnSegment45T16896D9 : AtomSource grid45 9 16896 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published45T16896 published45T16912) (sourceJoin published45T16928 published45T16944)) (sourceJoin (sourceJoin published45T16960 published45T16976) (sourceJoin published45T16992 published45T17008))) (sourceJoin (sourceJoin (sourceJoin published45T17024 published45T17040) (sourceJoin published45T17056 published45T17072)) (sourceJoin (sourceJoin published45T17088 (sourceJoin published45T17104 published45T17112)) (sourceJoin (sourceJoin published45T17120 published45T17128) (sourceJoin published45T17136 published45T17144))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published45T17152 published45T17160) (sourceJoin published45T17168 published45T17176)) (sourceJoin (sourceJoin published45T17184 published45T17192) (sourceJoin published45T17200 published45T17208))) (sourceJoin (sourceJoin (sourceJoin published45T17216 published45T17224) (sourceJoin published45T17232 published45T17240)) (sourceJoin (sourceJoin published45T17248 published45T17256) (sourceJoin published45T17264 published45T17272)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published45T17280 published45T17288) (sourceJoin published45T17296 published45T17304)) (sourceJoin (sourceJoin published45T17312 published45T17320) (sourceJoin published45T17328 published45T17336))) (sourceJoin (sourceJoin (sourceJoin published45T17344 published45T17352) (sourceJoin published45T17360 (sourceJoin (sourceJoin published45T17368 (sourceEmpty grid45 (by decide))) (sourceEmpty grid45 (by decide))))) (sourceEmpty grid45 (by decide))))))

noncomputable def columnSegment45T16384D10 : AtomSource grid45 10 16384 :=
  (sourceJoin columnSegment45T16384D9 columnSegment45T16896D9)

noncomputable def columnSegment45T16384D11 : AtomSource grid45 11 16384 :=
  (sourceJoin columnSegment45T16384D10 (sourceEmpty grid45 (by decide)))

noncomputable def columnSegment45T16384D12 : AtomSource grid45 12 16384 :=
  (sourceJoin columnSegment45T16384D11 (sourceEmpty grid45 (by decide)))

noncomputable def columnSegment45T16384D13 : AtomSource grid45 13 16384 :=
  (sourceJoin columnSegment45T16384D12 (sourceEmpty grid45 (by decide)))

noncomputable def columnSegment45T16384D14 : AtomSource grid45 14 16384 :=
  (sourceJoin columnSegment45T16384D13 (sourceEmpty grid45 (by decide)))

noncomputable def columnSegment45T0D15 : AtomSource grid45 15 0 :=
  (sourceJoin columnSegment45T0D14 columnSegment45T16384D14)

noncomputable def publishedFirst45 : GridRow grid45 1 := initialFromSource grid45 columnSegment45T0D15 (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

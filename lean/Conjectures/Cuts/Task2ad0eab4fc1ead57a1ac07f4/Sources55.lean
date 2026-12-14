import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

def evaluateWord : ℕ → ℕ
  | 0 => 0x861861861861861861861861861861861861
  | 1 => 0x7df85f85f7df8617e17e17df86185f85f861
  | 2 => 0x85f7e185f8617df85f7e17df8617e185f7e1
  | 3 => 0x7e17df8617df7df7df8618618617df8617e1
  | 4 => 0x85f8208617e07e17e081f85f81f8618207e1
  | 5 => 0x8607df86181f82181f7e08607e08617df821
  | 6 => 0x86179e86185e86185e7a18617a186179e861
  | 7 => 0x7e182085f8607e186081f7e181f85f8207e1
  | 8 => 0x7e07e185f82182181f8607e07e085f7e1821
  | 9 => 0x7df7a285f7e28617de8a17df7a185f7a2861
  | 10 => 0x7e17e17df85f85f7e17e185f85f8617e17e1
  | 11 => 0x7e08217e085f8207e082182085f8217e0821
  | 12 => 0x7df8617e185f7e17df8617e185f7e17df861
  | 13 => 0x85f7df7e17e185f8618617e185f85f7df7e1
  | 14 => 0x86081f7e07e182086082182085f81f7e0821
  | 15 => 0x86185f7df7e17e185f7e185f85f7df7e1861
  | 16 => 0x85f89e85f85e7df8628a17df7a17e17a27e1
  | 17 => 0x86085f85f81f81f8218607e07e07e17e1821
  | 18 => 0x86182085f7e085f7e081f7e181f7e1820861
  | 19 => 0x7e18a28617e27df7e27a18617a17df79e7e1
  | 20 => 0x7e086186182181f8217e08607e07df7df821
  | 21 => 0x7df82086186085f86081f85f81f7df820861
  | 22 => 0x7e32177fba298fb63822815d5d8161a78761
  | 23 => 0x7e269c7e88e48a87666a361e71d6219267a1
  | 24 => 0x7e181f7e18218618208207df7e07e18607e1
  | 25 => 0x7e08207e07e082086081f820821821820821
  | 26 => 0x7df81f7df8217df8208208617e0861860861
  | 27 => 0x7de99c7d88e479875a9a3a2271da2191a8a1
  | 28 => 0x7dde177c5a29745608e28ee35d8ee1a488e1
  | 29 => 0x85d2297c56178fba38e28ee35d815fa48761
  | 30 => 0x85e6a47d875c8a88e69a3a2271d61f91a7a1
  | 31 => 0x85f8217df81f8618208208617e07df8607e1
  | 32 => 0x8608207e08608207e081f82082181f820821
  | 33 => 0x8618217e181f7df8208207df7e085f860861
  | 34 => 0x8629a47e875c7988da6a361e71da1f9268a1
  | 35 => 0x863e297fb617745a0822815d5d8edfa788e1
  | _ => 0

def evaluate (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 6 j (evaluateWord i) : ℤ) - 32

def recoverWord : ℕ → ℕ
  | 0 => 0x80779aac18dcac179a80780779aac18dcac179a807800c38698800c38698698da0698698da0698698c38800698c38800968968968968
  | 1 => 0x8067acb6680049a8547fa8067acb6680049a8547faa1c80074ca1c80074c9688006989688006988b48005e48b48005e4698698968968
  | 2 => 0x7eb8cc53f800ac1734815815734ac180053f8cc7eba1c3c88b45e4c3874c96880069869880096874cc385e48b43c8a1c968698698968
  | 3 => 0x8027d6b66454b667d68028027d6b66454b667d6802a1c3c88b4a1c3c88b49682609689682609688b43c8a1c8b43c8a1c968968968968
  | 4 => 0x7f986653f72453f8667f980779aac18dcac179a8078003c8968800c38698968260968698da06989683c8800698c38800698968698968
  | 5 => 0x7f18788a580075b78880f7f18788a580075b78880f8003c89688003c8968698800968698800968698c38800698c38800698698968968
  | 6 => 0x8057c475bc8875b7c48058057c475bc8875b7c48055e48008b45e48008b49682609689682609688b48005e48b48005e4968968968968
  | 7 => 0x7fe82a49abac49a82a7fe7fe82a49abac49a82a7fea1c3c88b4a1c3c88b4698da0698698da06988b43c8a1c8b43c8a1c968968968968
  | 8 => 0x7fa85449a800b667ac8068067acb6680049a8547fa5e48008b4a1c80074c69880096896880069874c800a1c8b48005e4968698698968
  | 9 => 0x80f78875b8008a58787f17f18788a580075b78880f800c386988003c89689688006986988009689683c8800698c38800968698698968
  | 10 => 0x7fb83c8a53788a583c7fb7fb83c8a53788a583c7fb5e48008b45e48008b4698da0698698da06988b48005e48b48005e4968968968968
  | 11 => 0x815734ac180053f8cc7eb7eb8cc53f800ac1734815a1c3c88b45e4c3874c69880096896880069874cc385e48b43c8a1c968698698968
  | 12 => 0x815734ac180053f8cc7eb815734ac180053f8cc7eb5e4c3874c5e4c3874c6988009686988009688b43c8a1c8b43c8a1c698698968968
  | 13 => 0x7fb83c8a53788a583c7fb8057c475bc8875b7c4805a1c80074c5e48008b4698da069896826096874c800a1c8b48005e4698968698968
  | 14 => 0x80f78875b8008a58787f180f78875b8008a58787f18003c89688003c8968968800698968800698698c38800698c38800698698968968
  | 15 => 0x7fa85449a800b667ac8067fa85449a800b667ac806a1c80074ca1c80074c6988009686988009688b48005e48b48005e4698698968968
  | 16 => 0x7fe82a49abac49a82a7fe8027d6b66454b667d68025e4c3874ca1c3c88b4698da069896826096874cc385e48b43c8a1c698968698968
  | 17 => 0x8057c475bc8875b7c48057fb83c8a53788a583c7fba1c80074c5e48008b4968260968698da069874c800a1c8b48005e4698968698968
  | 18 => 0x7f18788a580075b78880f80f78875b8008a58787f1800c386988003c89686988009689688006989683c8800698c38800968698698968
  | 19 => 0x7f986653f72453f8667f97f986653f72453f8667f9800c38698800c38698968260968968260968698c38800698c38800968968968968
  | 20 => 0x8027d6b66454b667d68027fe82a49abac49a82a7fe5e4c3874ca1c3c88b4968260968698da069874cc385e48b43c8a1c698968698968
  | 21 => 0x7eb8cc53f800ac17348157eb8cc53f800ac17348155e4c3874c5e4c3874c9688006989688006988b43c8a1c8b43c8a1c698698968968
  | 22 => 0x8067acb6680049a8547fa7fa85449a800b667ac8065e48008b4a1c80074c96880069869880096874c800a1c8b48005e4968698698968
  | 23 => 0x80779aac18dcac179a8077f986653f72453f8667f98003c8968800c38698698da06989682609689683c8800698c38800698968698968
  | _ => 0

def recover (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 12 j (recoverWord i) : ℤ) - 2048

def expression (c i j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 36, recover c t * (evaluate t i * evaluate t j)

def coefficient (c i j : ℕ) : ℤ :=
  if j = residueMap35.difference c i then 8640 else 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12800 : AtomSource grid35 6 12800 :=
  storeProjection grid35 CommonBands.hb25600k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12864 : AtomSource grid35 6 12864 :=
  storeProjection grid35 CommonBands.hb25728k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12928 : AtomSource grid35 6 12928 :=
  storeProjection grid35 CommonBands.hb25856k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T12992 : AtomSource grid35 6 12992 :=
  storeProjection grid35 CommonBands.hb25984k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13056 : AtomSource grid35 6 13056 :=
  storeProjection grid35 CommonBands.hb26112k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13056 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13120 : AtomSource grid35 6 13120 :=
  storeProjection grid35 CommonBands.hb26240k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13184 : AtomSource grid35 6 13184 :=
  storeProjection grid35 CommonBands.hb26368k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13248 : AtomSource grid35 6 13248 :=
  storeProjection grid35 CommonBands.hb26496k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13248 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13312 : AtomSource grid35 6 13312 :=
  storeProjection grid35 CommonBands.hb26624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13376 : AtomSource grid35 6 13376 :=
  storeProjection grid35 CommonBands.hb26752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13440 : AtomSource grid35 6 13440 :=
  storeProjection grid35 CommonBands.hb26880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13504 : AtomSource grid35 6 13504 :=
  storeProjection grid35 CommonBands.hb27008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13568 : AtomSource grid35 6 13568 :=
  storeProjection grid35 CommonBands.hb27136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13568 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13632 : AtomSource grid35 6 13632 :=
  storeProjection grid35 CommonBands.hb27264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13696 : AtomSource grid35 6 13696 :=
  storeProjection grid35 CommonBands.hb27392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published35T13760 : AtomSource grid35 6 13760 :=
  storeProjection grid35 CommonBands.hb27520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13760 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Rank

namespace SourceWheelRank25Details
end SourceWheelRank25Details
open SourceWheelRank25Details

private abbrev SourceWheelRank25Details.smallPrimes : List ℕ := [2, 3, 7, 11, 13]

set_option maxRecDepth 20000 in
private noncomputable def SourceWheelRank25Details.table : {t : ℕ // t = prefixTable 14 6006 smallPrimes} := by
  refine ⟨?data,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 20000 in
noncomputable def wheelStage25 : CountStage 25 1521251317636050 := by
  let s0 := periodicStage 25 6006 961 table.val smallPrimes table.property
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  let s1 := s0.sift 17 3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s2 := s1.sift 19 4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s3 := s2.sift 23 12 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s4 := s3.sift 29 19 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s5 := s4.sift 31 21 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s6 := s5.sift 37 23 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s7 := s6.sift 41 11 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s7

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis0Certificate : PLift (∀ i j : Fin 24, expression 0 i.val j.val = coefficient 0 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis0 : ∀ i j : Fin 24, expression 0 i.val j.val = coefficient 0 i.val j.val := basis0Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis1Certificate : PLift (∀ i j : Fin 24, expression 1 i.val j.val = coefficient 1 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis1 : ∀ i j : Fin 24, expression 1 i.val j.val = coefficient 1 i.val j.val := basis1Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis10Certificate : PLift (∀ i j : Fin 24, expression 10 i.val j.val = coefficient 10 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis10 : ∀ i j : Fin 24, expression 10 i.val j.val = coefficient 10 i.val j.val := basis10Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis11Certificate : PLift (∀ i j : Fin 24, expression 11 i.val j.val = coefficient 11 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis11 : ∀ i j : Fin 24, expression 11 i.val j.val = coefficient 11 i.val j.val := basis11Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis12Certificate : PLift (∀ i j : Fin 24, expression 12 i.val j.val = coefficient 12 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis12 : ∀ i j : Fin 24, expression 12 i.val j.val = coefficient 12 i.val j.val := basis12Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis13Certificate : PLift (∀ i j : Fin 24, expression 13 i.val j.val = coefficient 13 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis13 : ∀ i j : Fin 24, expression 13 i.val j.val = coefficient 13 i.val j.val := basis13Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis14Certificate : PLift (∀ i j : Fin 24, expression 14 i.val j.val = coefficient 14 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis14 : ∀ i j : Fin 24, expression 14 i.val j.val = coefficient 14 i.val j.val := basis14Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis15Certificate : PLift (∀ i j : Fin 24, expression 15 i.val j.val = coefficient 15 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis15 : ∀ i j : Fin 24, expression 15 i.val j.val = coefficient 15 i.val j.val := basis15Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis16Certificate : PLift (∀ i j : Fin 24, expression 16 i.val j.val = coefficient 16 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis16 : ∀ i j : Fin 24, expression 16 i.val j.val = coefficient 16 i.val j.val := basis16Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis17Certificate : PLift (∀ i j : Fin 24, expression 17 i.val j.val = coefficient 17 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis17 : ∀ i j : Fin 24, expression 17 i.val j.val = coefficient 17 i.val j.val := basis17Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis18Certificate : PLift (∀ i j : Fin 24, expression 18 i.val j.val = coefficient 18 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis18 : ∀ i j : Fin 24, expression 18 i.val j.val = coefficient 18 i.val j.val := basis18Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis19Certificate : PLift (∀ i j : Fin 24, expression 19 i.val j.val = coefficient 19 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis19 : ∀ i j : Fin 24, expression 19 i.val j.val = coefficient 19 i.val j.val := basis19Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis2Certificate : PLift (∀ i j : Fin 24, expression 2 i.val j.val = coefficient 2 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis2 : ∀ i j : Fin 24, expression 2 i.val j.val = coefficient 2 i.val j.val := basis2Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis20Certificate : PLift (∀ i j : Fin 24, expression 20 i.val j.val = coefficient 20 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis20 : ∀ i j : Fin 24, expression 20 i.val j.val = coefficient 20 i.val j.val := basis20Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis21Certificate : PLift (∀ i j : Fin 24, expression 21 i.val j.val = coefficient 21 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis21 : ∀ i j : Fin 24, expression 21 i.val j.val = coefficient 21 i.val j.val := basis21Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis22Certificate : PLift (∀ i j : Fin 24, expression 22 i.val j.val = coefficient 22 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis22 : ∀ i j : Fin 24, expression 22 i.val j.val = coefficient 22 i.val j.val := basis22Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis23Certificate : PLift (∀ i j : Fin 24, expression 23 i.val j.val = coefficient 23 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis23 : ∀ i j : Fin 24, expression 23 i.val j.val = coefficient 23 i.val j.val := basis23Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis3Certificate : PLift (∀ i j : Fin 24, expression 3 i.val j.val = coefficient 3 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis3 : ∀ i j : Fin 24, expression 3 i.val j.val = coefficient 3 i.val j.val := basis3Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis4Certificate : PLift (∀ i j : Fin 24, expression 4 i.val j.val = coefficient 4 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis4 : ∀ i j : Fin 24, expression 4 i.val j.val = coefficient 4 i.val j.val := basis4Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis5Certificate : PLift (∀ i j : Fin 24, expression 5 i.val j.val = coefficient 5 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis5 : ∀ i j : Fin 24, expression 5 i.val j.val = coefficient 5 i.val j.val := basis5Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis6Certificate : PLift (∀ i j : Fin 24, expression 6 i.val j.val = coefficient 6 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis6 : ∀ i j : Fin 24, expression 6 i.val j.val = coefficient 6 i.val j.val := basis6Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis7Certificate : PLift (∀ i j : Fin 24, expression 7 i.val j.val = coefficient 7 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis7 : ∀ i j : Fin 24, expression 7 i.val j.val = coefficient 7 i.val j.val := basis7Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis8Certificate : PLift (∀ i j : Fin 24, expression 8 i.val j.val = coefficient 8 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis8 : ∀ i j : Fin 24, expression 8 i.val j.val = coefficient 8 i.val j.val := basis8Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis9Certificate : PLift (∀ i j : Fin 24, expression 9 i.val j.val = coefficient 9 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis9 : ∀ i j : Fin 24, expression 9 i.val j.val = coefficient 9 i.val j.val := basis9Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic35
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def columnSegment35T0D9 : AtomSource grid35 9 0 :=
  (sourceJoin (sourceJoin (sourceJoin published35T0 published35T64) (sourceJoin published35T128 published35T192)) (sourceJoin (sourceJoin published35T256 published35T320) (sourceJoin published35T384 published35T448)))

noncomputable def columnSegment35T512D9 : AtomSource grid35 9 512 :=
  (sourceJoin (sourceJoin (sourceJoin published35T512 published35T576) (sourceJoin published35T640 published35T704)) (sourceJoin (sourceJoin published35T768 published35T832) (sourceJoin published35T896 published35T960)))

noncomputable def columnSegment35T0D10 : AtomSource grid35 10 0 :=
  (sourceJoin columnSegment35T0D9 columnSegment35T512D9)

noncomputable def columnSegment35T1024D9 : AtomSource grid35 9 1024 :=
  (sourceJoin (sourceJoin (sourceJoin published35T1024 published35T1088) (sourceJoin published35T1152 published35T1216)) (sourceJoin (sourceJoin published35T1280 published35T1344) (sourceJoin published35T1408 published35T1472)))

noncomputable def columnSegment35T1536D9 : AtomSource grid35 9 1536 :=
  (sourceJoin (sourceJoin (sourceJoin published35T1536 published35T1600) (sourceJoin published35T1664 published35T1728)) (sourceJoin (sourceJoin published35T1792 published35T1856) (sourceJoin published35T1920 published35T1984)))

noncomputable def columnSegment35T1024D10 : AtomSource grid35 10 1024 :=
  (sourceJoin columnSegment35T1024D9 columnSegment35T1536D9)

noncomputable def columnSegment35T0D11 : AtomSource grid35 11 0 :=
  (sourceJoin columnSegment35T0D10 columnSegment35T1024D10)

noncomputable def columnSegment35T2048D9 : AtomSource grid35 9 2048 :=
  (sourceJoin (sourceJoin (sourceJoin published35T2048 published35T2112) (sourceJoin published35T2176 published35T2240)) (sourceJoin (sourceJoin published35T2304 published35T2368) (sourceJoin published35T2432 published35T2496)))

noncomputable def columnSegment35T2560D9 : AtomSource grid35 9 2560 :=
  (sourceJoin (sourceJoin (sourceJoin published35T2560 published35T2624) (sourceJoin published35T2688 published35T2752)) (sourceJoin (sourceJoin published35T2816 published35T2880) (sourceJoin published35T2944 published35T3008)))

noncomputable def columnSegment35T2048D10 : AtomSource grid35 10 2048 :=
  (sourceJoin columnSegment35T2048D9 columnSegment35T2560D9)

noncomputable def columnSegment35T3072D9 : AtomSource grid35 9 3072 :=
  (sourceJoin (sourceJoin (sourceJoin published35T3072 published35T3136) (sourceJoin published35T3200 published35T3264)) (sourceJoin (sourceJoin published35T3328 published35T3392) (sourceJoin published35T3456 published35T3520)))

noncomputable def columnSegment35T3584D9 : AtomSource grid35 9 3584 :=
  (sourceJoin (sourceJoin (sourceJoin published35T3584 published35T3648) (sourceJoin published35T3712 published35T3776)) (sourceJoin (sourceJoin published35T3840 published35T3904) (sourceJoin published35T3968 published35T4032)))

noncomputable def columnSegment35T3072D10 : AtomSource grid35 10 3072 :=
  (sourceJoin columnSegment35T3072D9 columnSegment35T3584D9)

noncomputable def columnSegment35T2048D11 : AtomSource grid35 11 2048 :=
  (sourceJoin columnSegment35T2048D10 columnSegment35T3072D10)

noncomputable def columnSegment35T0D12 : AtomSource grid35 12 0 :=
  (sourceJoin columnSegment35T0D11 columnSegment35T2048D11)

noncomputable def columnSegment35T4096D9 : AtomSource grid35 9 4096 :=
  (sourceJoin (sourceJoin (sourceJoin published35T4096 published35T4160) (sourceJoin published35T4224 published35T4288)) (sourceJoin (sourceJoin published35T4352 published35T4416) (sourceJoin published35T4480 published35T4544)))

noncomputable def columnSegment35T4608D9 : AtomSource grid35 9 4608 :=
  (sourceJoin (sourceJoin (sourceJoin published35T4608 published35T4672) (sourceJoin published35T4736 published35T4800)) (sourceJoin (sourceJoin published35T4864 published35T4928) (sourceJoin published35T4992 published35T5056)))

noncomputable def columnSegment35T4096D10 : AtomSource grid35 10 4096 :=
  (sourceJoin columnSegment35T4096D9 columnSegment35T4608D9)

noncomputable def columnSegment35T5120D9 : AtomSource grid35 9 5120 :=
  (sourceJoin (sourceJoin (sourceJoin published35T5120 published35T5184) (sourceJoin published35T5248 published35T5312)) (sourceJoin (sourceJoin published35T5376 published35T5440) (sourceJoin published35T5504 published35T5568)))

noncomputable def columnSegment35T5632D9 : AtomSource grid35 9 5632 :=
  (sourceJoin (sourceJoin (sourceJoin published35T5632 published35T5696) (sourceJoin published35T5760 published35T5824)) (sourceJoin (sourceJoin published35T5888 published35T5952) (sourceJoin published35T6016 published35T6080)))

noncomputable def columnSegment35T5120D10 : AtomSource grid35 10 5120 :=
  (sourceJoin columnSegment35T5120D9 columnSegment35T5632D9)

noncomputable def columnSegment35T4096D11 : AtomSource grid35 11 4096 :=
  (sourceJoin columnSegment35T4096D10 columnSegment35T5120D10)

noncomputable def columnSegment35T6144D9 : AtomSource grid35 9 6144 :=
  (sourceJoin (sourceJoin (sourceJoin published35T6144 published35T6208) (sourceJoin published35T6272 published35T6336)) (sourceJoin (sourceJoin published35T6400 published35T6464) (sourceJoin published35T6528 published35T6592)))

noncomputable def columnSegment35T6656D9 : AtomSource grid35 9 6656 :=
  (sourceJoin (sourceJoin (sourceJoin published35T6656 published35T6720) (sourceJoin published35T6784 published35T6848)) (sourceJoin (sourceJoin published35T6912 published35T6976) (sourceJoin published35T7040 published35T7104)))

noncomputable def columnSegment35T6144D10 : AtomSource grid35 10 6144 :=
  (sourceJoin columnSegment35T6144D9 columnSegment35T6656D9)

noncomputable def columnSegment35T7168D9 : AtomSource grid35 9 7168 :=
  (sourceJoin (sourceJoin (sourceJoin published35T7168 published35T7232) (sourceJoin published35T7296 published35T7360)) (sourceJoin (sourceJoin published35T7424 published35T7488) (sourceJoin published35T7552 published35T7616)))

noncomputable def columnSegment35T7680D9 : AtomSource grid35 9 7680 :=
  (sourceJoin (sourceJoin (sourceJoin published35T7680 published35T7744) (sourceJoin published35T7808 published35T7872)) (sourceJoin (sourceJoin published35T7936 published35T8000) (sourceJoin published35T8064 published35T8128)))

noncomputable def columnSegment35T7168D10 : AtomSource grid35 10 7168 :=
  (sourceJoin columnSegment35T7168D9 columnSegment35T7680D9)

noncomputable def columnSegment35T6144D11 : AtomSource grid35 11 6144 :=
  (sourceJoin columnSegment35T6144D10 columnSegment35T7168D10)

noncomputable def columnSegment35T4096D12 : AtomSource grid35 12 4096 :=
  (sourceJoin columnSegment35T4096D11 columnSegment35T6144D11)

noncomputable def columnSegment35T0D13 : AtomSource grid35 13 0 :=
  (sourceJoin columnSegment35T0D12 columnSegment35T4096D12)

noncomputable def columnSegment35T8192D9 : AtomSource grid35 9 8192 :=
  (sourceJoin (sourceJoin (sourceJoin published35T8192 published35T8256) (sourceJoin published35T8320 published35T8384)) (sourceJoin (sourceJoin published35T8448 published35T8512) (sourceJoin published35T8576 published35T8640)))

noncomputable def columnSegment35T8704D9 : AtomSource grid35 9 8704 :=
  (sourceJoin (sourceJoin (sourceJoin published35T8704 published35T8768) (sourceJoin published35T8832 published35T8896)) (sourceJoin (sourceJoin published35T8960 published35T9024) (sourceJoin published35T9088 published35T9152)))

noncomputable def columnSegment35T8192D10 : AtomSource grid35 10 8192 :=
  (sourceJoin columnSegment35T8192D9 columnSegment35T8704D9)

noncomputable def columnSegment35T9216D9 : AtomSource grid35 9 9216 :=
  (sourceJoin (sourceJoin (sourceJoin published35T9216 published35T9280) (sourceJoin published35T9344 published35T9408)) (sourceJoin (sourceJoin published35T9472 published35T9536) (sourceJoin published35T9600 published35T9664)))

noncomputable def columnSegment35T9728D9 : AtomSource grid35 9 9728 :=
  (sourceJoin (sourceJoin (sourceJoin published35T9728 published35T9792) (sourceJoin published35T9856 published35T9920)) (sourceJoin (sourceJoin published35T9984 published35T10048) (sourceJoin published35T10112 published35T10176)))

noncomputable def columnSegment35T9216D10 : AtomSource grid35 10 9216 :=
  (sourceJoin columnSegment35T9216D9 columnSegment35T9728D9)

noncomputable def columnSegment35T8192D11 : AtomSource grid35 11 8192 :=
  (sourceJoin columnSegment35T8192D10 columnSegment35T9216D10)

noncomputable def columnSegment35T10240D9 : AtomSource grid35 9 10240 :=
  (sourceJoin (sourceJoin (sourceJoin published35T10240 published35T10304) (sourceJoin published35T10368 published35T10432)) (sourceJoin (sourceJoin published35T10496 published35T10560) (sourceJoin published35T10624 published35T10688)))

noncomputable def columnSegment35T10752D9 : AtomSource grid35 9 10752 :=
  (sourceJoin (sourceJoin (sourceJoin published35T10752 published35T10816) (sourceJoin published35T10880 published35T10944)) (sourceJoin (sourceJoin published35T11008 published35T11072) (sourceJoin published35T11136 published35T11200)))

noncomputable def columnSegment35T10240D10 : AtomSource grid35 10 10240 :=
  (sourceJoin columnSegment35T10240D9 columnSegment35T10752D9)

noncomputable def columnSegment35T11264D9 : AtomSource grid35 9 11264 :=
  (sourceJoin (sourceJoin (sourceJoin published35T11264 published35T11328) (sourceJoin published35T11392 published35T11456)) (sourceJoin (sourceJoin published35T11520 published35T11584) (sourceJoin published35T11648 published35T11712)))

noncomputable def columnSegment35T11776D9 : AtomSource grid35 9 11776 :=
  (sourceJoin (sourceJoin (sourceJoin published35T11776 published35T11840) (sourceJoin published35T11904 published35T11968)) (sourceJoin (sourceJoin published35T12032 published35T12096) (sourceJoin published35T12160 published35T12224)))

noncomputable def columnSegment35T11264D10 : AtomSource grid35 10 11264 :=
  (sourceJoin columnSegment35T11264D9 columnSegment35T11776D9)

noncomputable def columnSegment35T10240D11 : AtomSource grid35 11 10240 :=
  (sourceJoin columnSegment35T10240D10 columnSegment35T11264D10)

noncomputable def columnSegment35T8192D12 : AtomSource grid35 12 8192 :=
  (sourceJoin columnSegment35T8192D11 columnSegment35T10240D11)

noncomputable def columnSegment35T12288D9 : AtomSource grid35 9 12288 :=
  (sourceJoin (sourceJoin (sourceJoin published35T12288 published35T12352) (sourceJoin published35T12416 published35T12480)) (sourceJoin (sourceJoin published35T12544 published35T12608) (sourceJoin published35T12672 published35T12736)))

noncomputable def columnSegment35T12800D9 : AtomSource grid35 9 12800 :=
  (sourceJoin (sourceJoin (sourceJoin published35T12800 published35T12864) (sourceJoin published35T12928 published35T12992)) (sourceJoin (sourceJoin published35T13056 published35T13120) (sourceJoin published35T13184 published35T13248)))

noncomputable def columnSegment35T12288D10 : AtomSource grid35 10 12288 :=
  (sourceJoin columnSegment35T12288D9 columnSegment35T12800D9)

noncomputable def columnSegment35T13312D9 : AtomSource grid35 9 13312 :=
  (sourceJoin (sourceJoin (sourceJoin published35T13312 published35T13376) (sourceJoin published35T13440 published35T13504)) (sourceJoin (sourceJoin published35T13568 published35T13632) (sourceJoin published35T13696 published35T13760)))

noncomputable def columnSegment35T13824D9 : AtomSource grid35 9 13824 :=
  (sourceJoin (sourceJoin (sourceJoin published35T13824 published35T13888) (sourceJoin published35T13952 published35T14016)) (sourceJoin (sourceJoin published35T14080 published35T14144) (sourceJoin published35T14208 published35T14272)))

noncomputable def columnSegment35T13312D10 : AtomSource grid35 10 13312 :=
  (sourceJoin columnSegment35T13312D9 columnSegment35T13824D9)

noncomputable def columnSegment35T12288D11 : AtomSource grid35 11 12288 :=
  (sourceJoin columnSegment35T12288D10 columnSegment35T13312D10)

noncomputable def columnSegment35T14336D9 : AtomSource grid35 9 14336 :=
  (sourceJoin (sourceJoin (sourceJoin published35T14336 published35T14400) (sourceJoin published35T14464 published35T14528)) (sourceJoin (sourceJoin published35T14592 published35T14656) (sourceJoin published35T14720 published35T14784)))

noncomputable def columnSegment35T14848D9 : AtomSource grid35 9 14848 :=
  (sourceJoin (sourceJoin (sourceJoin published35T14848 published35T14912) (sourceJoin published35T14976 published35T15040)) (sourceJoin (sourceJoin published35T15104 published35T15168) (sourceJoin published35T15232 published35T15296)))

noncomputable def columnSegment35T14336D10 : AtomSource grid35 10 14336 :=
  (sourceJoin columnSegment35T14336D9 columnSegment35T14848D9)

noncomputable def columnSegment35T15360D9 : AtomSource grid35 9 15360 :=
  (sourceJoin (sourceJoin (sourceJoin published35T15360 published35T15424) (sourceJoin published35T15488 published35T15552)) (sourceJoin (sourceJoin published35T15616 (sourceJoin published35T15680 published35T15712)) (sourceJoin (sourceJoin published35T15744 published35T15776) (sourceJoin published35T15808 published35T15840))))

noncomputable def columnSegment35T15872D9 : AtomSource grid35 9 15872 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin published35T15872 published35T15904) (sourceJoin published35T15936 published35T15968)) (sourceJoin (sourceJoin published35T16000 published35T16032) (sourceJoin published35T16064 published35T16096))) (sourceJoin (sourceJoin (sourceJoin published35T16128 published35T16160) (sourceJoin published35T16192 published35T16224)) (sourceJoin (sourceJoin published35T16256 published35T16288) (sourceJoin published35T16320 published35T16352))))

noncomputable def columnSegment35T15360D10 : AtomSource grid35 10 15360 :=
  (sourceJoin columnSegment35T15360D9 columnSegment35T15872D9)

noncomputable def columnSegment35T14336D11 : AtomSource grid35 11 14336 :=
  (sourceJoin columnSegment35T14336D10 columnSegment35T15360D10)

noncomputable def columnSegment35T12288D12 : AtomSource grid35 12 12288 :=
  (sourceJoin columnSegment35T12288D11 columnSegment35T14336D11)

noncomputable def columnSegment35T8192D13 : AtomSource grid35 13 8192 :=
  (sourceJoin columnSegment35T8192D12 columnSegment35T12288D12)

noncomputable def columnSegment35T0D14 : AtomSource grid35 14 0 :=
  (sourceJoin columnSegment35T0D13 columnSegment35T8192D13)

noncomputable def columnSegment35T16384D9 : AtomSource grid35 9 16384 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published35T16384 published35T16400) (sourceJoin published35T16416 published35T16432)) (sourceJoin (sourceJoin published35T16448 published35T16464) (sourceJoin published35T16480 published35T16496))) (sourceJoin (sourceJoin (sourceJoin published35T16512 published35T16528) (sourceJoin published35T16544 published35T16560)) (sourceJoin (sourceJoin published35T16576 published35T16592) (sourceJoin published35T16608 published35T16624)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published35T16640 published35T16656) (sourceJoin published35T16672 published35T16688)) (sourceJoin (sourceJoin published35T16704 published35T16720) (sourceJoin published35T16736 published35T16752))) (sourceJoin (sourceJoin (sourceJoin published35T16768 published35T16784) (sourceJoin published35T16800 published35T16816)) (sourceJoin (sourceJoin published35T16832 published35T16848) (sourceJoin published35T16864 published35T16880)))))

noncomputable def columnSegment35T16896D9 : AtomSource grid35 9 16896 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published35T16896 published35T16912) (sourceJoin published35T16928 published35T16944)) (sourceJoin (sourceJoin published35T16960 published35T16976) (sourceJoin published35T16992 published35T17008))) (sourceJoin (sourceJoin (sourceJoin published35T17024 published35T17040) (sourceJoin published35T17056 published35T17072)) (sourceJoin (sourceJoin published35T17088 (sourceJoin published35T17104 published35T17112)) (sourceJoin (sourceJoin published35T17120 published35T17128) (sourceJoin published35T17136 published35T17144))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published35T17152 published35T17160) (sourceJoin published35T17168 published35T17176)) (sourceJoin (sourceJoin published35T17184 published35T17192) (sourceJoin published35T17200 published35T17208))) (sourceJoin (sourceJoin (sourceJoin published35T17216 published35T17224) (sourceJoin published35T17232 published35T17240)) (sourceJoin (sourceJoin published35T17248 published35T17256) (sourceJoin published35T17264 published35T17272)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published35T17280 published35T17288) (sourceJoin published35T17296 published35T17304)) (sourceJoin (sourceJoin published35T17312 published35T17320) (sourceJoin published35T17328 published35T17336))) (sourceJoin (sourceJoin (sourceJoin published35T17344 published35T17352) (sourceJoin published35T17360 (sourceJoin (sourceJoin published35T17368 (sourceEmpty grid35 (by decide))) (sourceEmpty grid35 (by decide))))) (sourceEmpty grid35 (by decide))))))

noncomputable def columnSegment35T16384D10 : AtomSource grid35 10 16384 :=
  (sourceJoin columnSegment35T16384D9 columnSegment35T16896D9)

noncomputable def columnSegment35T16384D11 : AtomSource grid35 11 16384 :=
  (sourceJoin columnSegment35T16384D10 (sourceEmpty grid35 (by decide)))

noncomputable def columnSegment35T16384D12 : AtomSource grid35 12 16384 :=
  (sourceJoin columnSegment35T16384D11 (sourceEmpty grid35 (by decide)))

noncomputable def columnSegment35T16384D13 : AtomSource grid35 13 16384 :=
  (sourceJoin columnSegment35T16384D12 (sourceEmpty grid35 (by decide)))

noncomputable def columnSegment35T16384D14 : AtomSource grid35 14 16384 :=
  (sourceJoin columnSegment35T16384D13 (sourceEmpty grid35 (by decide)))

noncomputable def columnSegment35T0D15 : AtomSource grid35 15 0 :=
  (sourceJoin columnSegment35T0D14 columnSegment35T16384D14)

noncomputable def publishedFirst35 : GridRow grid35 1 := initialFromSource grid35 columnSegment35T0D15 (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def assembleSegments35 {a : ℕ} (ha : a < 35)
    (part0 : {v : ℕ // v=columnSegment35T0D9.data a})
    (part1 : {v : ℕ // v=columnSegment35T512D9.data a})
    (part2 : {v : ℕ // v=columnSegment35T1024D9.data a})
    (part3 : {v : ℕ // v=columnSegment35T1536D9.data a})
    (part4 : {v : ℕ // v=columnSegment35T2048D9.data a})
    (part5 : {v : ℕ // v=columnSegment35T2560D9.data a})
    (part6 : {v : ℕ // v=columnSegment35T3072D9.data a})
    (part7 : {v : ℕ // v=columnSegment35T3584D9.data a})
    (part8 : {v : ℕ // v=columnSegment35T4096D9.data a})
    (part9 : {v : ℕ // v=columnSegment35T4608D9.data a})
    (part10 : {v : ℕ // v=columnSegment35T5120D9.data a})
    (part11 : {v : ℕ // v=columnSegment35T5632D9.data a})
    (part12 : {v : ℕ // v=columnSegment35T6144D9.data a})
    (part13 : {v : ℕ // v=columnSegment35T6656D9.data a})
    (part14 : {v : ℕ // v=columnSegment35T7168D9.data a})
    (part15 : {v : ℕ // v=columnSegment35T7680D9.data a})
    (part16 : {v : ℕ // v=columnSegment35T8192D9.data a})
    (part17 : {v : ℕ // v=columnSegment35T8704D9.data a})
    (part18 : {v : ℕ // v=columnSegment35T9216D9.data a})
    (part19 : {v : ℕ // v=columnSegment35T9728D9.data a})
    (part20 : {v : ℕ // v=columnSegment35T10240D9.data a})
    (part21 : {v : ℕ // v=columnSegment35T10752D9.data a})
    (part22 : {v : ℕ // v=columnSegment35T11264D9.data a})
    (part23 : {v : ℕ // v=columnSegment35T11776D9.data a})
    (part24 : {v : ℕ // v=columnSegment35T12288D9.data a})
    (part25 : {v : ℕ // v=columnSegment35T12800D9.data a})
    (part26 : {v : ℕ // v=columnSegment35T13312D9.data a})
    (part27 : {v : ℕ // v=columnSegment35T13824D9.data a})
    (part28 : {v : ℕ // v=columnSegment35T14336D9.data a})
    (part29 : {v : ℕ // v=columnSegment35T14848D9.data a})
    (part30 : {v : ℕ // v=columnSegment35T15360D9.data a})
    (part31 : {v : ℕ // v=columnSegment35T15872D9.data a})
    (part32 : {v : ℕ // v=columnSegment35T16384D9.data a})
    (part33 : {v : ℕ // v=columnSegment35T16896D9.data a}) : AtomColumn grid35 15 0 a :=
  (combineColumns (g:=grid35) (d:=14) (t:=0) (a:=a)
    (combineColumns (g:=grid35) (d:=13) (t:=0) (a:=a)
      (combineColumns (g:=grid35) (d:=12) (t:=0) (a:=a)
        (combineColumns (g:=grid35) (d:=11) (t:=0) (a:=a)
          (combineColumns (g:=grid35) (d:=10) (t:=0) (a:=a)
            (combineColumns (g:=grid35) (d:=9) (t:=0) (a:=a)
              (columnOfSource columnSegment35T0D9 ha part0)
              (columnOfSource columnSegment35T512D9 ha part1))
            (combineColumns (g:=grid35) (d:=9) (t:=1024) (a:=a)
              (columnOfSource columnSegment35T1024D9 ha part2)
              (columnOfSource columnSegment35T1536D9 ha part3)))
          (combineColumns (g:=grid35) (d:=10) (t:=2048) (a:=a)
            (combineColumns (g:=grid35) (d:=9) (t:=2048) (a:=a)
              (columnOfSource columnSegment35T2048D9 ha part4)
              (columnOfSource columnSegment35T2560D9 ha part5))
            (combineColumns (g:=grid35) (d:=9) (t:=3072) (a:=a)
              (columnOfSource columnSegment35T3072D9 ha part6)
              (columnOfSource columnSegment35T3584D9 ha part7))))
        (combineColumns (g:=grid35) (d:=11) (t:=4096) (a:=a)
          (combineColumns (g:=grid35) (d:=10) (t:=4096) (a:=a)
            (combineColumns (g:=grid35) (d:=9) (t:=4096) (a:=a)
              (columnOfSource columnSegment35T4096D9 ha part8)
              (columnOfSource columnSegment35T4608D9 ha part9))
            (combineColumns (g:=grid35) (d:=9) (t:=5120) (a:=a)
              (columnOfSource columnSegment35T5120D9 ha part10)
              (columnOfSource columnSegment35T5632D9 ha part11)))
          (combineColumns (g:=grid35) (d:=10) (t:=6144) (a:=a)
            (combineColumns (g:=grid35) (d:=9) (t:=6144) (a:=a)
              (columnOfSource columnSegment35T6144D9 ha part12)
              (columnOfSource columnSegment35T6656D9 ha part13))
            (combineColumns (g:=grid35) (d:=9) (t:=7168) (a:=a)
              (columnOfSource columnSegment35T7168D9 ha part14)
              (columnOfSource columnSegment35T7680D9 ha part15)))))
      (combineColumns (g:=grid35) (d:=12) (t:=8192) (a:=a)
        (combineColumns (g:=grid35) (d:=11) (t:=8192) (a:=a)
          (combineColumns (g:=grid35) (d:=10) (t:=8192) (a:=a)
            (combineColumns (g:=grid35) (d:=9) (t:=8192) (a:=a)
              (columnOfSource columnSegment35T8192D9 ha part16)
              (columnOfSource columnSegment35T8704D9 ha part17))
            (combineColumns (g:=grid35) (d:=9) (t:=9216) (a:=a)
              (columnOfSource columnSegment35T9216D9 ha part18)
              (columnOfSource columnSegment35T9728D9 ha part19)))
          (combineColumns (g:=grid35) (d:=10) (t:=10240) (a:=a)
            (combineColumns (g:=grid35) (d:=9) (t:=10240) (a:=a)
              (columnOfSource columnSegment35T10240D9 ha part20)
              (columnOfSource columnSegment35T10752D9 ha part21))
            (combineColumns (g:=grid35) (d:=9) (t:=11264) (a:=a)
              (columnOfSource columnSegment35T11264D9 ha part22)
              (columnOfSource columnSegment35T11776D9 ha part23))))
        (combineColumns (g:=grid35) (d:=11) (t:=12288) (a:=a)
          (combineColumns (g:=grid35) (d:=10) (t:=12288) (a:=a)
            (combineColumns (g:=grid35) (d:=9) (t:=12288) (a:=a)
              (columnOfSource columnSegment35T12288D9 ha part24)
              (columnOfSource columnSegment35T12800D9 ha part25))
            (combineColumns (g:=grid35) (d:=9) (t:=13312) (a:=a)
              (columnOfSource columnSegment35T13312D9 ha part26)
              (columnOfSource columnSegment35T13824D9 ha part27)))
          (combineColumns (g:=grid35) (d:=10) (t:=14336) (a:=a)
            (combineColumns (g:=grid35) (d:=9) (t:=14336) (a:=a)
              (columnOfSource columnSegment35T14336D9 ha part28)
              (columnOfSource columnSegment35T14848D9 ha part29))
            (combineColumns (g:=grid35) (d:=9) (t:=15360) (a:=a)
              (columnOfSource columnSegment35T15360D9 ha part30)
              (columnOfSource columnSegment35T15872D9 ha part31))))))
    (combineColumns (g:=grid35) (d:=13) (t:=16384) (a:=a)
      (combineColumns (g:=grid35) (d:=12) (t:=16384) (a:=a)
        (combineColumns (g:=grid35) (d:=11) (t:=16384) (a:=a)
          (combineColumns (g:=grid35) (d:=10) (t:=16384) (a:=a)
            (combineColumns (g:=grid35) (d:=9) (t:=16384) (a:=a)
              (columnOfSource columnSegment35T16384D9 ha part32)
              (columnOfSource columnSegment35T16896D9 ha part33))
            (emptyColumn (d:=10) (t:=17408) (a:=a) grid35 ha (by decide)))
          (emptyColumn (d:=11) (t:=18432) (a:=a) grid35 ha (by decide)))
        (emptyColumn (d:=12) (t:=20480) (a:=a) grid35 ha (by decide)))
      (emptyColumn (d:=13) (t:=24576) (a:=a) grid35 ha (by decide))))

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C0Details
end SourcePackedColumn35C0Details
open SourcePackedColumn35C0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part0 := savedNatural (columnSegment35T0D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part1 := savedNatural (columnSegment35T512D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part2 := savedNatural (columnSegment35T1024D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part3 := savedNatural (columnSegment35T1536D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part4 := savedNatural (columnSegment35T2048D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part5 := savedNatural (columnSegment35T2560D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part6 := savedNatural (columnSegment35T3072D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part7 := savedNatural (columnSegment35T3584D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part8 := savedNatural (columnSegment35T4096D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part9 := savedNatural (columnSegment35T4608D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part10 := savedNatural (columnSegment35T5120D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part11 := savedNatural (columnSegment35T5632D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part12 := savedNatural (columnSegment35T6144D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part13 := savedNatural (columnSegment35T6656D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part14 := savedNatural (columnSegment35T7168D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part15 := savedNatural (columnSegment35T7680D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part16 := savedNatural (columnSegment35T8192D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part17 := savedNatural (columnSegment35T8704D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part18 := savedNatural (columnSegment35T9216D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part19 := savedNatural (columnSegment35T9728D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part20 := savedNatural (columnSegment35T10240D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part21 := savedNatural (columnSegment35T10752D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part22 := savedNatural (columnSegment35T11264D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part23 := savedNatural (columnSegment35T11776D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part24 := savedNatural (columnSegment35T12288D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part25 := savedNatural (columnSegment35T12800D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part26 := savedNatural (columnSegment35T13312D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part27 := savedNatural (columnSegment35T13824D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part28 := savedNatural (columnSegment35T14336D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part29 := savedNatural (columnSegment35T14848D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part30 := savedNatural (columnSegment35T15360D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part31 := savedNatural (columnSegment35T15872D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part32 := savedNatural (columnSegment35T16384D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.part33 := savedNatural (columnSegment35T16896D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.assembled : AtomColumn grid35 15 0 1 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C0Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A1 : AtomColumn grid35 15 0 1 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C1Details
end SourcePackedColumn35C1Details
open SourcePackedColumn35C1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part0 := savedNatural (columnSegment35T0D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part1 := savedNatural (columnSegment35T512D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part2 := savedNatural (columnSegment35T1024D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part3 := savedNatural (columnSegment35T1536D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part4 := savedNatural (columnSegment35T2048D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part5 := savedNatural (columnSegment35T2560D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part6 := savedNatural (columnSegment35T3072D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part7 := savedNatural (columnSegment35T3584D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part8 := savedNatural (columnSegment35T4096D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part9 := savedNatural (columnSegment35T4608D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part10 := savedNatural (columnSegment35T5120D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part11 := savedNatural (columnSegment35T5632D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part12 := savedNatural (columnSegment35T6144D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part13 := savedNatural (columnSegment35T6656D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part14 := savedNatural (columnSegment35T7168D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part15 := savedNatural (columnSegment35T7680D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part16 := savedNatural (columnSegment35T8192D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part17 := savedNatural (columnSegment35T8704D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part18 := savedNatural (columnSegment35T9216D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part19 := savedNatural (columnSegment35T9728D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part20 := savedNatural (columnSegment35T10240D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part21 := savedNatural (columnSegment35T10752D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part22 := savedNatural (columnSegment35T11264D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part23 := savedNatural (columnSegment35T11776D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part24 := savedNatural (columnSegment35T12288D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part25 := savedNatural (columnSegment35T12800D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part26 := savedNatural (columnSegment35T13312D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part27 := savedNatural (columnSegment35T13824D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part28 := savedNatural (columnSegment35T14336D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part29 := savedNatural (columnSegment35T14848D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part30 := savedNatural (columnSegment35T15360D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part31 := savedNatural (columnSegment35T15872D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part32 := savedNatural (columnSegment35T16384D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.part33 := savedNatural (columnSegment35T16896D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.assembled : AtomColumn grid35 15 0 2 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C1Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A2 : AtomColumn grid35 15 0 2 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C11Details
end SourcePackedColumn35C11Details
open SourcePackedColumn35C11Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part0 := savedNatural (columnSegment35T0D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part1 := savedNatural (columnSegment35T512D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part2 := savedNatural (columnSegment35T1024D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part3 := savedNatural (columnSegment35T1536D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part4 := savedNatural (columnSegment35T2048D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part5 := savedNatural (columnSegment35T2560D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part6 := savedNatural (columnSegment35T3072D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part7 := savedNatural (columnSegment35T3584D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part8 := savedNatural (columnSegment35T4096D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part9 := savedNatural (columnSegment35T4608D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part10 := savedNatural (columnSegment35T5120D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part11 := savedNatural (columnSegment35T5632D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part12 := savedNatural (columnSegment35T6144D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part13 := savedNatural (columnSegment35T6656D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part14 := savedNatural (columnSegment35T7168D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part15 := savedNatural (columnSegment35T7680D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part16 := savedNatural (columnSegment35T8192D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part17 := savedNatural (columnSegment35T8704D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part18 := savedNatural (columnSegment35T9216D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part19 := savedNatural (columnSegment35T9728D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part20 := savedNatural (columnSegment35T10240D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part21 := savedNatural (columnSegment35T10752D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part22 := savedNatural (columnSegment35T11264D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part23 := savedNatural (columnSegment35T11776D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part24 := savedNatural (columnSegment35T12288D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part25 := savedNatural (columnSegment35T12800D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part26 := savedNatural (columnSegment35T13312D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part27 := savedNatural (columnSegment35T13824D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part28 := savedNatural (columnSegment35T14336D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part29 := savedNatural (columnSegment35T14848D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part30 := savedNatural (columnSegment35T15360D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part31 := savedNatural (columnSegment35T15872D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part32 := savedNatural (columnSegment35T16384D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.part33 := savedNatural (columnSegment35T16896D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.assembled : AtomColumn grid35 15 0 17 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C11Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A17 : AtomColumn grid35 15 0 17 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C13Details
end SourcePackedColumn35C13Details
open SourcePackedColumn35C13Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part0 := savedNatural (columnSegment35T0D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part1 := savedNatural (columnSegment35T512D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part2 := savedNatural (columnSegment35T1024D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part3 := savedNatural (columnSegment35T1536D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part4 := savedNatural (columnSegment35T2048D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part5 := savedNatural (columnSegment35T2560D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part6 := savedNatural (columnSegment35T3072D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part7 := savedNatural (columnSegment35T3584D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part8 := savedNatural (columnSegment35T4096D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part9 := savedNatural (columnSegment35T4608D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part10 := savedNatural (columnSegment35T5120D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part11 := savedNatural (columnSegment35T5632D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part12 := savedNatural (columnSegment35T6144D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part13 := savedNatural (columnSegment35T6656D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part14 := savedNatural (columnSegment35T7168D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part15 := savedNatural (columnSegment35T7680D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part16 := savedNatural (columnSegment35T8192D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part17 := savedNatural (columnSegment35T8704D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part18 := savedNatural (columnSegment35T9216D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part19 := savedNatural (columnSegment35T9728D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part20 := savedNatural (columnSegment35T10240D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part21 := savedNatural (columnSegment35T10752D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part22 := savedNatural (columnSegment35T11264D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part23 := savedNatural (columnSegment35T11776D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part24 := savedNatural (columnSegment35T12288D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part25 := savedNatural (columnSegment35T12800D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part26 := savedNatural (columnSegment35T13312D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part27 := savedNatural (columnSegment35T13824D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part28 := savedNatural (columnSegment35T14336D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part29 := savedNatural (columnSegment35T14848D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part30 := savedNatural (columnSegment35T15360D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part31 := savedNatural (columnSegment35T15872D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part32 := savedNatural (columnSegment35T16384D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.part33 := savedNatural (columnSegment35T16896D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.assembled : AtomColumn grid35 15 0 19 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C13Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A19 : AtomColumn grid35 15 0 19 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C15Details
end SourcePackedColumn35C15Details
open SourcePackedColumn35C15Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part0 := savedNatural (columnSegment35T0D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part1 := savedNatural (columnSegment35T512D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part2 := savedNatural (columnSegment35T1024D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part3 := savedNatural (columnSegment35T1536D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part4 := savedNatural (columnSegment35T2048D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part5 := savedNatural (columnSegment35T2560D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part6 := savedNatural (columnSegment35T3072D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part7 := savedNatural (columnSegment35T3584D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part8 := savedNatural (columnSegment35T4096D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part9 := savedNatural (columnSegment35T4608D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part10 := savedNatural (columnSegment35T5120D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part11 := savedNatural (columnSegment35T5632D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part12 := savedNatural (columnSegment35T6144D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part13 := savedNatural (columnSegment35T6656D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part14 := savedNatural (columnSegment35T7168D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part15 := savedNatural (columnSegment35T7680D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part16 := savedNatural (columnSegment35T8192D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part17 := savedNatural (columnSegment35T8704D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part18 := savedNatural (columnSegment35T9216D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part19 := savedNatural (columnSegment35T9728D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part20 := savedNatural (columnSegment35T10240D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part21 := savedNatural (columnSegment35T10752D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part22 := savedNatural (columnSegment35T11264D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part23 := savedNatural (columnSegment35T11776D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part24 := savedNatural (columnSegment35T12288D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part25 := savedNatural (columnSegment35T12800D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part26 := savedNatural (columnSegment35T13312D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part27 := savedNatural (columnSegment35T13824D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part28 := savedNatural (columnSegment35T14336D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part29 := savedNatural (columnSegment35T14848D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part30 := savedNatural (columnSegment35T15360D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part31 := savedNatural (columnSegment35T15872D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part32 := savedNatural (columnSegment35T16384D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.part33 := savedNatural (columnSegment35T16896D9.data 23)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.assembled : AtomColumn grid35 15 0 23 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C15Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A23 : AtomColumn grid35 15 0 23 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C18Details
end SourcePackedColumn35C18Details
open SourcePackedColumn35C18Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part0 := savedNatural (columnSegment35T0D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part1 := savedNatural (columnSegment35T512D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part2 := savedNatural (columnSegment35T1024D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part3 := savedNatural (columnSegment35T1536D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part4 := savedNatural (columnSegment35T2048D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part5 := savedNatural (columnSegment35T2560D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part6 := savedNatural (columnSegment35T3072D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part7 := savedNatural (columnSegment35T3584D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part8 := savedNatural (columnSegment35T4096D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part9 := savedNatural (columnSegment35T4608D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part10 := savedNatural (columnSegment35T5120D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part11 := savedNatural (columnSegment35T5632D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part12 := savedNatural (columnSegment35T6144D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part13 := savedNatural (columnSegment35T6656D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part14 := savedNatural (columnSegment35T7168D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part15 := savedNatural (columnSegment35T7680D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part16 := savedNatural (columnSegment35T8192D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part17 := savedNatural (columnSegment35T8704D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part18 := savedNatural (columnSegment35T9216D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part19 := savedNatural (columnSegment35T9728D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part20 := savedNatural (columnSegment35T10240D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part21 := savedNatural (columnSegment35T10752D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part22 := savedNatural (columnSegment35T11264D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part23 := savedNatural (columnSegment35T11776D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part24 := savedNatural (columnSegment35T12288D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part25 := savedNatural (columnSegment35T12800D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part26 := savedNatural (columnSegment35T13312D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part27 := savedNatural (columnSegment35T13824D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part28 := savedNatural (columnSegment35T14336D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part29 := savedNatural (columnSegment35T14848D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part30 := savedNatural (columnSegment35T15360D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part31 := savedNatural (columnSegment35T15872D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part32 := savedNatural (columnSegment35T16384D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.part33 := savedNatural (columnSegment35T16896D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.assembled : AtomColumn grid35 15 0 27 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C18Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A27 : AtomColumn grid35 15 0 27 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C19Details
end SourcePackedColumn35C19Details
open SourcePackedColumn35C19Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part0 := savedNatural (columnSegment35T0D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part1 := savedNatural (columnSegment35T512D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part2 := savedNatural (columnSegment35T1024D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part3 := savedNatural (columnSegment35T1536D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part4 := savedNatural (columnSegment35T2048D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part5 := savedNatural (columnSegment35T2560D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part6 := savedNatural (columnSegment35T3072D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part7 := savedNatural (columnSegment35T3584D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part8 := savedNatural (columnSegment35T4096D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part9 := savedNatural (columnSegment35T4608D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part10 := savedNatural (columnSegment35T5120D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part11 := savedNatural (columnSegment35T5632D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part12 := savedNatural (columnSegment35T6144D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part13 := savedNatural (columnSegment35T6656D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part14 := savedNatural (columnSegment35T7168D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part15 := savedNatural (columnSegment35T7680D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part16 := savedNatural (columnSegment35T8192D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part17 := savedNatural (columnSegment35T8704D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part18 := savedNatural (columnSegment35T9216D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part19 := savedNatural (columnSegment35T9728D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part20 := savedNatural (columnSegment35T10240D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part21 := savedNatural (columnSegment35T10752D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part22 := savedNatural (columnSegment35T11264D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part23 := savedNatural (columnSegment35T11776D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part24 := savedNatural (columnSegment35T12288D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part25 := savedNatural (columnSegment35T12800D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part26 := savedNatural (columnSegment35T13312D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part27 := savedNatural (columnSegment35T13824D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part28 := savedNatural (columnSegment35T14336D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part29 := savedNatural (columnSegment35T14848D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part30 := savedNatural (columnSegment35T15360D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part31 := savedNatural (columnSegment35T15872D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part32 := savedNatural (columnSegment35T16384D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.part33 := savedNatural (columnSegment35T16896D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.assembled : AtomColumn grid35 15 0 29 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C19Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A29 : AtomColumn grid35 15 0 29 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C2Details
end SourcePackedColumn35C2Details
open SourcePackedColumn35C2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part0 := savedNatural (columnSegment35T0D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part1 := savedNatural (columnSegment35T512D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part2 := savedNatural (columnSegment35T1024D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part3 := savedNatural (columnSegment35T1536D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part4 := savedNatural (columnSegment35T2048D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part5 := savedNatural (columnSegment35T2560D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part6 := savedNatural (columnSegment35T3072D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part7 := savedNatural (columnSegment35T3584D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part8 := savedNatural (columnSegment35T4096D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part9 := savedNatural (columnSegment35T4608D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part10 := savedNatural (columnSegment35T5120D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part11 := savedNatural (columnSegment35T5632D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part12 := savedNatural (columnSegment35T6144D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part13 := savedNatural (columnSegment35T6656D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part14 := savedNatural (columnSegment35T7168D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part15 := savedNatural (columnSegment35T7680D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part16 := savedNatural (columnSegment35T8192D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part17 := savedNatural (columnSegment35T8704D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part18 := savedNatural (columnSegment35T9216D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part19 := savedNatural (columnSegment35T9728D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part20 := savedNatural (columnSegment35T10240D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part21 := savedNatural (columnSegment35T10752D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part22 := savedNatural (columnSegment35T11264D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part23 := savedNatural (columnSegment35T11776D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part24 := savedNatural (columnSegment35T12288D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part25 := savedNatural (columnSegment35T12800D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part26 := savedNatural (columnSegment35T13312D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part27 := savedNatural (columnSegment35T13824D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part28 := savedNatural (columnSegment35T14336D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part29 := savedNatural (columnSegment35T14848D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part30 := savedNatural (columnSegment35T15360D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part31 := savedNatural (columnSegment35T15872D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part32 := savedNatural (columnSegment35T16384D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.part33 := savedNatural (columnSegment35T16896D9.data 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.assembled : AtomColumn grid35 15 0 3 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C2Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A3 : AtomColumn grid35 15 0 3 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C21Details
end SourcePackedColumn35C21Details
open SourcePackedColumn35C21Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part0 := savedNatural (columnSegment35T0D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part1 := savedNatural (columnSegment35T512D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part2 := savedNatural (columnSegment35T1024D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part3 := savedNatural (columnSegment35T1536D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part4 := savedNatural (columnSegment35T2048D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part5 := savedNatural (columnSegment35T2560D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part6 := savedNatural (columnSegment35T3072D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part7 := savedNatural (columnSegment35T3584D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part8 := savedNatural (columnSegment35T4096D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part9 := savedNatural (columnSegment35T4608D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part10 := savedNatural (columnSegment35T5120D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part11 := savedNatural (columnSegment35T5632D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part12 := savedNatural (columnSegment35T6144D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part13 := savedNatural (columnSegment35T6656D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part14 := savedNatural (columnSegment35T7168D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part15 := savedNatural (columnSegment35T7680D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part16 := savedNatural (columnSegment35T8192D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part17 := savedNatural (columnSegment35T8704D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part18 := savedNatural (columnSegment35T9216D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part19 := savedNatural (columnSegment35T9728D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part20 := savedNatural (columnSegment35T10240D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part21 := savedNatural (columnSegment35T10752D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part22 := savedNatural (columnSegment35T11264D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part23 := savedNatural (columnSegment35T11776D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part24 := savedNatural (columnSegment35T12288D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part25 := savedNatural (columnSegment35T12800D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part26 := savedNatural (columnSegment35T13312D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part27 := savedNatural (columnSegment35T13824D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part28 := savedNatural (columnSegment35T14336D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part29 := savedNatural (columnSegment35T14848D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part30 := savedNatural (columnSegment35T15360D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part31 := savedNatural (columnSegment35T15872D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part32 := savedNatural (columnSegment35T16384D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.part33 := savedNatural (columnSegment35T16896D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.assembled : AtomColumn grid35 15 0 32 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C21Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A32 : AtomColumn grid35 15 0 32 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C23Details
end SourcePackedColumn35C23Details
open SourcePackedColumn35C23Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part0 := savedNatural (columnSegment35T0D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part1 := savedNatural (columnSegment35T512D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part2 := savedNatural (columnSegment35T1024D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part3 := savedNatural (columnSegment35T1536D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part4 := savedNatural (columnSegment35T2048D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part5 := savedNatural (columnSegment35T2560D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part6 := savedNatural (columnSegment35T3072D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part7 := savedNatural (columnSegment35T3584D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part8 := savedNatural (columnSegment35T4096D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part9 := savedNatural (columnSegment35T4608D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part10 := savedNatural (columnSegment35T5120D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part11 := savedNatural (columnSegment35T5632D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part12 := savedNatural (columnSegment35T6144D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part13 := savedNatural (columnSegment35T6656D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part14 := savedNatural (columnSegment35T7168D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part15 := savedNatural (columnSegment35T7680D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part16 := savedNatural (columnSegment35T8192D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part17 := savedNatural (columnSegment35T8704D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part18 := savedNatural (columnSegment35T9216D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part19 := savedNatural (columnSegment35T9728D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part20 := savedNatural (columnSegment35T10240D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part21 := savedNatural (columnSegment35T10752D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part22 := savedNatural (columnSegment35T11264D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part23 := savedNatural (columnSegment35T11776D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part24 := savedNatural (columnSegment35T12288D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part25 := savedNatural (columnSegment35T12800D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part26 := savedNatural (columnSegment35T13312D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part27 := savedNatural (columnSegment35T13824D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part28 := savedNatural (columnSegment35T14336D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part29 := savedNatural (columnSegment35T14848D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part30 := savedNatural (columnSegment35T15360D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part31 := savedNatural (columnSegment35T15872D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part32 := savedNatural (columnSegment35T16384D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.part33 := savedNatural (columnSegment35T16896D9.data 34)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.assembled : AtomColumn grid35 15 0 34 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C23Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A34 : AtomColumn grid35 15 0 34 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C3Details
end SourcePackedColumn35C3Details
open SourcePackedColumn35C3Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part0 := savedNatural (columnSegment35T0D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part1 := savedNatural (columnSegment35T512D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part2 := savedNatural (columnSegment35T1024D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part3 := savedNatural (columnSegment35T1536D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part4 := savedNatural (columnSegment35T2048D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part5 := savedNatural (columnSegment35T2560D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part6 := savedNatural (columnSegment35T3072D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part7 := savedNatural (columnSegment35T3584D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part8 := savedNatural (columnSegment35T4096D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part9 := savedNatural (columnSegment35T4608D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part10 := savedNatural (columnSegment35T5120D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part11 := savedNatural (columnSegment35T5632D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part12 := savedNatural (columnSegment35T6144D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part13 := savedNatural (columnSegment35T6656D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part14 := savedNatural (columnSegment35T7168D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part15 := savedNatural (columnSegment35T7680D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part16 := savedNatural (columnSegment35T8192D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part17 := savedNatural (columnSegment35T8704D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part18 := savedNatural (columnSegment35T9216D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part19 := savedNatural (columnSegment35T9728D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part20 := savedNatural (columnSegment35T10240D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part21 := savedNatural (columnSegment35T10752D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part22 := savedNatural (columnSegment35T11264D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part23 := savedNatural (columnSegment35T11776D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part24 := savedNatural (columnSegment35T12288D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part25 := savedNatural (columnSegment35T12800D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part26 := savedNatural (columnSegment35T13312D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part27 := savedNatural (columnSegment35T13824D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part28 := savedNatural (columnSegment35T14336D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part29 := savedNatural (columnSegment35T14848D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part30 := savedNatural (columnSegment35T15360D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part31 := savedNatural (columnSegment35T15872D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part32 := savedNatural (columnSegment35T16384D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.part33 := savedNatural (columnSegment35T16896D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.assembled : AtomColumn grid35 15 0 4 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C3Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A4 : AtomColumn grid35 15 0 4 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn35C5Details
end SourcePackedColumn35C5Details
open SourcePackedColumn35C5Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part0 := savedNatural (columnSegment35T0D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part1 := savedNatural (columnSegment35T512D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part2 := savedNatural (columnSegment35T1024D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part3 := savedNatural (columnSegment35T1536D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part4 := savedNatural (columnSegment35T2048D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part5 := savedNatural (columnSegment35T2560D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part6 := savedNatural (columnSegment35T3072D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part7 := savedNatural (columnSegment35T3584D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part8 := savedNatural (columnSegment35T4096D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part9 := savedNatural (columnSegment35T4608D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part10 := savedNatural (columnSegment35T5120D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part11 := savedNatural (columnSegment35T5632D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part12 := savedNatural (columnSegment35T6144D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part13 := savedNatural (columnSegment35T6656D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part14 := savedNatural (columnSegment35T7168D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part15 := savedNatural (columnSegment35T7680D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part16 := savedNatural (columnSegment35T8192D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part17 := savedNatural (columnSegment35T8704D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part18 := savedNatural (columnSegment35T9216D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part19 := savedNatural (columnSegment35T9728D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part20 := savedNatural (columnSegment35T10240D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part21 := savedNatural (columnSegment35T10752D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part22 := savedNatural (columnSegment35T11264D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part23 := savedNatural (columnSegment35T11776D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part24 := savedNatural (columnSegment35T12288D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part25 := savedNatural (columnSegment35T12800D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part26 := savedNatural (columnSegment35T13312D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part27 := savedNatural (columnSegment35T13824D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part28 := savedNatural (columnSegment35T14336D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part29 := savedNatural (columnSegment35T14848D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part30 := savedNatural (columnSegment35T15360D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part31 := savedNatural (columnSegment35T15872D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part32 := savedNatural (columnSegment35T16384D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.part33 := savedNatural (columnSegment35T16896D9.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.assembled : AtomColumn grid35 15 0 8 :=
  assembleSegments35 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn35C5Details.numeral := savedNatural assembled.data

noncomputable def compactColumn35A8 : AtomColumn grid35 15 0 8 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

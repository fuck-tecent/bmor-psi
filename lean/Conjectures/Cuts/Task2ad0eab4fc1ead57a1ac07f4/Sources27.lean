import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources124
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources126
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources18
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources19
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources23
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources28
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources32
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources43
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources5
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources58

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.Boxes PrimePowerAP.Edges

abbrev error33 : ℚ := 378807008/1616615

theorem bin_rank33 (rank : RankBand 33 (10^12/53) wheelStage33.count density33 63)
    {a x : ℕ} (ha : a < 33) (hc : a.Coprime 33) (hu : x ≤ 10^12) :
    |(signedRank 33 a x wheelStage33.count:ℚ)-rankModel 33 a x wheelStage33.count density33|≤
      (tailDivs x).card*tierError 63 172 2 (bucketFor (x/10^9)-1) :=
  tier_error_of_range wheelStage33.correct (by decide) (by decide) (by decide) ha hc hu (by decide : 0 < 53)
    uniform_density33 (by decide +kernel) (by decide +kernel) (by decide) rank

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def discrepancyBlock33_18Certificate : PLift (DiscrepancyRange33 2176 6) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem discrepancyBlock33_18 : DiscrepancyRange33 2176 6 := discrepancyBlock33_18Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8192 : AtomSource grid33 6 8192 :=
  storeProjection grid33 CommonBands.hb16384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8256 : AtomSource grid33 6 8256 :=
  storeProjection grid33 CommonBands.hb16512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8320 : AtomSource grid33 6 8320 :=
  storeProjection grid33 CommonBands.hb16640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8384 : AtomSource grid33 6 8384 :=
  storeProjection grid33 CommonBands.hb16768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8448 : AtomSource grid33 6 8448 :=
  storeProjection grid33 CommonBands.hb16896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8448 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8512 : AtomSource grid33 6 8512 :=
  storeProjection grid33 CommonBands.hb17024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8576 : AtomSource grid33 6 8576 :=
  storeProjection grid33 CommonBands.hb17152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8640 : AtomSource grid33 6 8640 :=
  storeProjection grid33 CommonBands.hb17280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8640 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2048 : AtomSource grid33 6 2048 :=
  storeProjection grid33 CommonBands.hb4096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2112 : AtomSource grid33 6 2112 :=
  storeProjection grid33 CommonBands.hb4224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2176 : AtomSource grid33 6 2176 :=
  storeProjection grid33 CommonBands.hb4352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2240 : AtomSource grid33 6 2240 :=
  storeProjection grid33 CommonBands.hb4480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2304 : AtomSource grid33 6 2304 :=
  storeProjection grid33 CommonBands.hb4608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2368 : AtomSource grid33 6 2368 :=
  storeProjection grid33 CommonBands.hb4736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2432 : AtomSource grid33 6 2432 :=
  storeProjection grid33 CommonBands.hb4864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T2496 : AtomSource grid33 6 2496 :=
  storeProjection grid33 CommonBands.hb4992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2496 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At1024Certificate : PLift (DiscrepancyRange33 1024 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At1024 : DiscrepancyRange33 1024 32 := rankRun33At1024Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At1088Certificate : PLift (DiscrepancyRange33 1088 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At1088 : DiscrepancyRange33 1088 32 := rankRun33At1088Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At1120Certificate : PLift (DiscrepancyRange33 1120 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At1120 : DiscrepancyRange33 1120 32 := rankRun33At1120Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At448Certificate : PLift (DiscrepancyRange33 448 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At448 : DiscrepancyRange33 448 32 := rankRun33At448Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At544Certificate : PLift (DiscrepancyRange33 544 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At544 : DiscrepancyRange33 544 32 := rankRun33At544Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At576Certificate : PLift (DiscrepancyRange33 576 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At576 : DiscrepancyRange33 576 32 := rankRun33At576Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At608Certificate : PLift (DiscrepancyRange33 608 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At608 : DiscrepancyRange33 608 32 := rankRun33At608Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At672Certificate : PLift (DiscrepancyRange33 672 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At672 : DiscrepancyRange33 672 32 := rankRun33At672Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At704Certificate : PLift (DiscrepancyRange33 704 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At704 : DiscrepancyRange33 704 32 := rankRun33At704Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At768Certificate : PLift (DiscrepancyRange33 768 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At768 : DiscrepancyRange33 768 32 := rankRun33At768Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At832Certificate : PLift (DiscrepancyRange33 832 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At832 : DiscrepancyRange33 832 32 := rankRun33At832Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At928Certificate : PLift (DiscrepancyRange33 928 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At928 : DiscrepancyRange33 928 32 := rankRun33At928Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At960Certificate : PLift (DiscrepancyRange33 960 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At960 : DiscrepancyRange33 960 32 := rankRun33At960Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def columnSegment33T0D9 : AtomSource grid33 9 0 :=
  (sourceJoin (sourceJoin (sourceJoin published33T0 published33T64) (sourceJoin published33T128 published33T192)) (sourceJoin (sourceJoin published33T256 published33T320) (sourceJoin published33T384 published33T448)))

noncomputable def columnSegment33T512D9 : AtomSource grid33 9 512 :=
  (sourceJoin (sourceJoin (sourceJoin published33T512 published33T576) (sourceJoin published33T640 published33T704)) (sourceJoin (sourceJoin published33T768 published33T832) (sourceJoin published33T896 published33T960)))

noncomputable def columnSegment33T0D10 : AtomSource grid33 10 0 :=
  (sourceJoin columnSegment33T0D9 columnSegment33T512D9)

noncomputable def columnSegment33T1024D9 : AtomSource grid33 9 1024 :=
  (sourceJoin (sourceJoin (sourceJoin published33T1024 published33T1088) (sourceJoin published33T1152 published33T1216)) (sourceJoin (sourceJoin published33T1280 published33T1344) (sourceJoin published33T1408 published33T1472)))

noncomputable def columnSegment33T1536D9 : AtomSource grid33 9 1536 :=
  (sourceJoin (sourceJoin (sourceJoin published33T1536 published33T1600) (sourceJoin published33T1664 published33T1728)) (sourceJoin (sourceJoin published33T1792 published33T1856) (sourceJoin published33T1920 published33T1984)))

noncomputable def columnSegment33T1024D10 : AtomSource grid33 10 1024 :=
  (sourceJoin columnSegment33T1024D9 columnSegment33T1536D9)

noncomputable def columnSegment33T0D11 : AtomSource grid33 11 0 :=
  (sourceJoin columnSegment33T0D10 columnSegment33T1024D10)

noncomputable def columnSegment33T2048D9 : AtomSource grid33 9 2048 :=
  (sourceJoin (sourceJoin (sourceJoin published33T2048 published33T2112) (sourceJoin published33T2176 published33T2240)) (sourceJoin (sourceJoin published33T2304 published33T2368) (sourceJoin published33T2432 published33T2496)))

noncomputable def columnSegment33T2560D9 : AtomSource grid33 9 2560 :=
  (sourceJoin (sourceJoin (sourceJoin published33T2560 published33T2624) (sourceJoin published33T2688 published33T2752)) (sourceJoin (sourceJoin published33T2816 published33T2880) (sourceJoin published33T2944 published33T3008)))

noncomputable def columnSegment33T2048D10 : AtomSource grid33 10 2048 :=
  (sourceJoin columnSegment33T2048D9 columnSegment33T2560D9)

noncomputable def columnSegment33T3072D9 : AtomSource grid33 9 3072 :=
  (sourceJoin (sourceJoin (sourceJoin published33T3072 published33T3136) (sourceJoin published33T3200 published33T3264)) (sourceJoin (sourceJoin published33T3328 published33T3392) (sourceJoin published33T3456 published33T3520)))

noncomputable def columnSegment33T3584D9 : AtomSource grid33 9 3584 :=
  (sourceJoin (sourceJoin (sourceJoin published33T3584 published33T3648) (sourceJoin published33T3712 published33T3776)) (sourceJoin (sourceJoin published33T3840 published33T3904) (sourceJoin published33T3968 published33T4032)))

noncomputable def columnSegment33T3072D10 : AtomSource grid33 10 3072 :=
  (sourceJoin columnSegment33T3072D9 columnSegment33T3584D9)

noncomputable def columnSegment33T2048D11 : AtomSource grid33 11 2048 :=
  (sourceJoin columnSegment33T2048D10 columnSegment33T3072D10)

noncomputable def columnSegment33T0D12 : AtomSource grid33 12 0 :=
  (sourceJoin columnSegment33T0D11 columnSegment33T2048D11)

noncomputable def columnSegment33T4096D9 : AtomSource grid33 9 4096 :=
  (sourceJoin (sourceJoin (sourceJoin published33T4096 published33T4160) (sourceJoin published33T4224 published33T4288)) (sourceJoin (sourceJoin published33T4352 published33T4416) (sourceJoin published33T4480 published33T4544)))

noncomputable def columnSegment33T4608D9 : AtomSource grid33 9 4608 :=
  (sourceJoin (sourceJoin (sourceJoin published33T4608 published33T4672) (sourceJoin published33T4736 published33T4800)) (sourceJoin (sourceJoin published33T4864 published33T4928) (sourceJoin published33T4992 published33T5056)))

noncomputable def columnSegment33T4096D10 : AtomSource grid33 10 4096 :=
  (sourceJoin columnSegment33T4096D9 columnSegment33T4608D9)

noncomputable def columnSegment33T5120D9 : AtomSource grid33 9 5120 :=
  (sourceJoin (sourceJoin (sourceJoin published33T5120 published33T5184) (sourceJoin published33T5248 published33T5312)) (sourceJoin (sourceJoin published33T5376 published33T5440) (sourceJoin published33T5504 published33T5568)))

noncomputable def columnSegment33T5632D9 : AtomSource grid33 9 5632 :=
  (sourceJoin (sourceJoin (sourceJoin published33T5632 published33T5696) (sourceJoin published33T5760 published33T5824)) (sourceJoin (sourceJoin published33T5888 published33T5952) (sourceJoin published33T6016 published33T6080)))

noncomputable def columnSegment33T5120D10 : AtomSource grid33 10 5120 :=
  (sourceJoin columnSegment33T5120D9 columnSegment33T5632D9)

noncomputable def columnSegment33T4096D11 : AtomSource grid33 11 4096 :=
  (sourceJoin columnSegment33T4096D10 columnSegment33T5120D10)

noncomputable def columnSegment33T6144D9 : AtomSource grid33 9 6144 :=
  (sourceJoin (sourceJoin (sourceJoin published33T6144 published33T6208) (sourceJoin published33T6272 published33T6336)) (sourceJoin (sourceJoin published33T6400 published33T6464) (sourceJoin published33T6528 published33T6592)))

noncomputable def columnSegment33T6656D9 : AtomSource grid33 9 6656 :=
  (sourceJoin (sourceJoin (sourceJoin published33T6656 published33T6720) (sourceJoin published33T6784 published33T6848)) (sourceJoin (sourceJoin published33T6912 published33T6976) (sourceJoin published33T7040 published33T7104)))

noncomputable def columnSegment33T6144D10 : AtomSource grid33 10 6144 :=
  (sourceJoin columnSegment33T6144D9 columnSegment33T6656D9)

noncomputable def columnSegment33T7168D9 : AtomSource grid33 9 7168 :=
  (sourceJoin (sourceJoin (sourceJoin published33T7168 published33T7232) (sourceJoin published33T7296 published33T7360)) (sourceJoin (sourceJoin published33T7424 published33T7488) (sourceJoin published33T7552 published33T7616)))

noncomputable def columnSegment33T7680D9 : AtomSource grid33 9 7680 :=
  (sourceJoin (sourceJoin (sourceJoin published33T7680 published33T7744) (sourceJoin published33T7808 published33T7872)) (sourceJoin (sourceJoin published33T7936 published33T8000) (sourceJoin published33T8064 published33T8128)))

noncomputable def columnSegment33T7168D10 : AtomSource grid33 10 7168 :=
  (sourceJoin columnSegment33T7168D9 columnSegment33T7680D9)

noncomputable def columnSegment33T6144D11 : AtomSource grid33 11 6144 :=
  (sourceJoin columnSegment33T6144D10 columnSegment33T7168D10)

noncomputable def columnSegment33T4096D12 : AtomSource grid33 12 4096 :=
  (sourceJoin columnSegment33T4096D11 columnSegment33T6144D11)

noncomputable def columnSegment33T0D13 : AtomSource grid33 13 0 :=
  (sourceJoin columnSegment33T0D12 columnSegment33T4096D12)

noncomputable def columnSegment33T8192D9 : AtomSource grid33 9 8192 :=
  (sourceJoin (sourceJoin (sourceJoin published33T8192 published33T8256) (sourceJoin published33T8320 published33T8384)) (sourceJoin (sourceJoin published33T8448 published33T8512) (sourceJoin published33T8576 published33T8640)))

noncomputable def columnSegment33T8704D9 : AtomSource grid33 9 8704 :=
  (sourceJoin (sourceJoin (sourceJoin published33T8704 published33T8768) (sourceJoin published33T8832 published33T8896)) (sourceJoin (sourceJoin published33T8960 published33T9024) (sourceJoin published33T9088 published33T9152)))

noncomputable def columnSegment33T8192D10 : AtomSource grid33 10 8192 :=
  (sourceJoin columnSegment33T8192D9 columnSegment33T8704D9)

noncomputable def columnSegment33T9216D9 : AtomSource grid33 9 9216 :=
  (sourceJoin (sourceJoin (sourceJoin published33T9216 published33T9280) (sourceJoin published33T9344 published33T9408)) (sourceJoin (sourceJoin published33T9472 published33T9536) (sourceJoin published33T9600 published33T9664)))

noncomputable def columnSegment33T9728D9 : AtomSource grid33 9 9728 :=
  (sourceJoin (sourceJoin (sourceJoin published33T9728 published33T9792) (sourceJoin published33T9856 published33T9920)) (sourceJoin (sourceJoin published33T9984 published33T10048) (sourceJoin published33T10112 published33T10176)))

noncomputable def columnSegment33T9216D10 : AtomSource grid33 10 9216 :=
  (sourceJoin columnSegment33T9216D9 columnSegment33T9728D9)

noncomputable def columnSegment33T8192D11 : AtomSource grid33 11 8192 :=
  (sourceJoin columnSegment33T8192D10 columnSegment33T9216D10)

noncomputable def columnSegment33T10240D9 : AtomSource grid33 9 10240 :=
  (sourceJoin (sourceJoin (sourceJoin published33T10240 published33T10304) (sourceJoin published33T10368 published33T10432)) (sourceJoin (sourceJoin published33T10496 published33T10560) (sourceJoin published33T10624 published33T10688)))

noncomputable def columnSegment33T10752D9 : AtomSource grid33 9 10752 :=
  (sourceJoin (sourceJoin (sourceJoin published33T10752 published33T10816) (sourceJoin published33T10880 published33T10944)) (sourceJoin (sourceJoin published33T11008 published33T11072) (sourceJoin published33T11136 published33T11200)))

noncomputable def columnSegment33T10240D10 : AtomSource grid33 10 10240 :=
  (sourceJoin columnSegment33T10240D9 columnSegment33T10752D9)

noncomputable def columnSegment33T11264D9 : AtomSource grid33 9 11264 :=
  (sourceJoin (sourceJoin (sourceJoin published33T11264 published33T11328) (sourceJoin published33T11392 published33T11456)) (sourceJoin (sourceJoin published33T11520 published33T11584) (sourceJoin published33T11648 published33T11712)))

noncomputable def columnSegment33T11776D9 : AtomSource grid33 9 11776 :=
  (sourceJoin (sourceJoin (sourceJoin published33T11776 published33T11840) (sourceJoin published33T11904 published33T11968)) (sourceJoin (sourceJoin published33T12032 published33T12096) (sourceJoin published33T12160 published33T12224)))

noncomputable def columnSegment33T11264D10 : AtomSource grid33 10 11264 :=
  (sourceJoin columnSegment33T11264D9 columnSegment33T11776D9)

noncomputable def columnSegment33T10240D11 : AtomSource grid33 11 10240 :=
  (sourceJoin columnSegment33T10240D10 columnSegment33T11264D10)

noncomputable def columnSegment33T8192D12 : AtomSource grid33 12 8192 :=
  (sourceJoin columnSegment33T8192D11 columnSegment33T10240D11)

noncomputable def columnSegment33T12288D9 : AtomSource grid33 9 12288 :=
  (sourceJoin (sourceJoin (sourceJoin published33T12288 published33T12352) (sourceJoin published33T12416 published33T12480)) (sourceJoin (sourceJoin published33T12544 published33T12608) (sourceJoin published33T12672 published33T12736)))

noncomputable def columnSegment33T12800D9 : AtomSource grid33 9 12800 :=
  (sourceJoin (sourceJoin (sourceJoin published33T12800 published33T12864) (sourceJoin published33T12928 published33T12992)) (sourceJoin (sourceJoin published33T13056 published33T13120) (sourceJoin published33T13184 published33T13248)))

noncomputable def columnSegment33T12288D10 : AtomSource grid33 10 12288 :=
  (sourceJoin columnSegment33T12288D9 columnSegment33T12800D9)

noncomputable def columnSegment33T13312D9 : AtomSource grid33 9 13312 :=
  (sourceJoin (sourceJoin (sourceJoin published33T13312 published33T13376) (sourceJoin published33T13440 published33T13504)) (sourceJoin (sourceJoin published33T13568 published33T13632) (sourceJoin published33T13696 published33T13760)))

noncomputable def columnSegment33T13824D9 : AtomSource grid33 9 13824 :=
  (sourceJoin (sourceJoin (sourceJoin published33T13824 published33T13888) (sourceJoin published33T13952 published33T14016)) (sourceJoin (sourceJoin published33T14080 published33T14144) (sourceJoin published33T14208 published33T14272)))

noncomputable def columnSegment33T13312D10 : AtomSource grid33 10 13312 :=
  (sourceJoin columnSegment33T13312D9 columnSegment33T13824D9)

noncomputable def columnSegment33T12288D11 : AtomSource grid33 11 12288 :=
  (sourceJoin columnSegment33T12288D10 columnSegment33T13312D10)

noncomputable def columnSegment33T14336D9 : AtomSource grid33 9 14336 :=
  (sourceJoin (sourceJoin (sourceJoin published33T14336 published33T14400) (sourceJoin published33T14464 published33T14528)) (sourceJoin (sourceJoin published33T14592 published33T14656) (sourceJoin published33T14720 published33T14784)))

noncomputable def columnSegment33T14848D9 : AtomSource grid33 9 14848 :=
  (sourceJoin (sourceJoin (sourceJoin published33T14848 published33T14912) (sourceJoin published33T14976 published33T15040)) (sourceJoin (sourceJoin published33T15104 published33T15168) (sourceJoin published33T15232 published33T15296)))

noncomputable def columnSegment33T14336D10 : AtomSource grid33 10 14336 :=
  (sourceJoin columnSegment33T14336D9 columnSegment33T14848D9)

noncomputable def columnSegment33T15360D9 : AtomSource grid33 9 15360 :=
  (sourceJoin (sourceJoin (sourceJoin published33T15360 published33T15424) (sourceJoin published33T15488 published33T15552)) (sourceJoin (sourceJoin published33T15616 (sourceJoin published33T15680 published33T15712)) (sourceJoin (sourceJoin published33T15744 published33T15776) (sourceJoin published33T15808 published33T15840))))

noncomputable def columnSegment33T15872D9 : AtomSource grid33 9 15872 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin published33T15872 published33T15904) (sourceJoin published33T15936 published33T15968)) (sourceJoin (sourceJoin published33T16000 published33T16032) (sourceJoin published33T16064 published33T16096))) (sourceJoin (sourceJoin (sourceJoin published33T16128 published33T16160) (sourceJoin published33T16192 published33T16224)) (sourceJoin (sourceJoin published33T16256 published33T16288) (sourceJoin published33T16320 published33T16352))))

noncomputable def columnSegment33T15360D10 : AtomSource grid33 10 15360 :=
  (sourceJoin columnSegment33T15360D9 columnSegment33T15872D9)

noncomputable def columnSegment33T14336D11 : AtomSource grid33 11 14336 :=
  (sourceJoin columnSegment33T14336D10 columnSegment33T15360D10)

noncomputable def columnSegment33T12288D12 : AtomSource grid33 12 12288 :=
  (sourceJoin columnSegment33T12288D11 columnSegment33T14336D11)

noncomputable def columnSegment33T8192D13 : AtomSource grid33 13 8192 :=
  (sourceJoin columnSegment33T8192D12 columnSegment33T12288D12)

noncomputable def columnSegment33T0D14 : AtomSource grid33 14 0 :=
  (sourceJoin columnSegment33T0D13 columnSegment33T8192D13)

noncomputable def columnSegment33T16384D9 : AtomSource grid33 9 16384 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published33T16384 published33T16400) (sourceJoin published33T16416 published33T16432)) (sourceJoin (sourceJoin published33T16448 published33T16464) (sourceJoin published33T16480 published33T16496))) (sourceJoin (sourceJoin (sourceJoin published33T16512 published33T16528) (sourceJoin published33T16544 published33T16560)) (sourceJoin (sourceJoin published33T16576 published33T16592) (sourceJoin published33T16608 published33T16624)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published33T16640 published33T16656) (sourceJoin published33T16672 published33T16688)) (sourceJoin (sourceJoin published33T16704 published33T16720) (sourceJoin published33T16736 published33T16752))) (sourceJoin (sourceJoin (sourceJoin published33T16768 published33T16784) (sourceJoin published33T16800 published33T16816)) (sourceJoin (sourceJoin published33T16832 published33T16848) (sourceJoin published33T16864 published33T16880)))))

noncomputable def columnSegment33T16896D9 : AtomSource grid33 9 16896 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published33T16896 published33T16912) (sourceJoin published33T16928 published33T16944)) (sourceJoin (sourceJoin published33T16960 published33T16976) (sourceJoin published33T16992 published33T17008))) (sourceJoin (sourceJoin (sourceJoin published33T17024 published33T17040) (sourceJoin published33T17056 published33T17072)) (sourceJoin (sourceJoin published33T17088 (sourceJoin published33T17104 published33T17112)) (sourceJoin (sourceJoin published33T17120 published33T17128) (sourceJoin published33T17136 published33T17144))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published33T17152 published33T17160) (sourceJoin published33T17168 published33T17176)) (sourceJoin (sourceJoin published33T17184 published33T17192) (sourceJoin published33T17200 published33T17208))) (sourceJoin (sourceJoin (sourceJoin published33T17216 published33T17224) (sourceJoin published33T17232 published33T17240)) (sourceJoin (sourceJoin published33T17248 published33T17256) (sourceJoin published33T17264 published33T17272)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published33T17280 published33T17288) (sourceJoin published33T17296 published33T17304)) (sourceJoin (sourceJoin published33T17312 published33T17320) (sourceJoin published33T17328 published33T17336))) (sourceJoin (sourceJoin (sourceJoin published33T17344 published33T17352) (sourceJoin published33T17360 (sourceJoin (sourceJoin published33T17368 (sourceEmpty grid33 (by decide))) (sourceEmpty grid33 (by decide))))) (sourceEmpty grid33 (by decide))))))

noncomputable def columnSegment33T16384D10 : AtomSource grid33 10 16384 :=
  (sourceJoin columnSegment33T16384D9 columnSegment33T16896D9)

noncomputable def columnSegment33T16384D11 : AtomSource grid33 11 16384 :=
  (sourceJoin columnSegment33T16384D10 (sourceEmpty grid33 (by decide)))

noncomputable def columnSegment33T16384D12 : AtomSource grid33 12 16384 :=
  (sourceJoin columnSegment33T16384D11 (sourceEmpty grid33 (by decide)))

noncomputable def columnSegment33T16384D13 : AtomSource grid33 13 16384 :=
  (sourceJoin columnSegment33T16384D12 (sourceEmpty grid33 (by decide)))

noncomputable def columnSegment33T16384D14 : AtomSource grid33 14 16384 :=
  (sourceJoin columnSegment33T16384D13 (sourceEmpty grid33 (by decide)))

noncomputable def columnSegment33T0D15 : AtomSource grid33 15 0 :=
  (sourceJoin columnSegment33T0D14 columnSegment33T16384D14)

noncomputable def publishedFirst33 : GridRow grid33 1 := initialFromSource grid33 columnSegment33T0D15 (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def assembleSegments33 {a : ℕ} (ha : a < 33)
    (part0 : {v : ℕ // v=columnSegment33T0D9.data a})
    (part1 : {v : ℕ // v=columnSegment33T512D9.data a})
    (part2 : {v : ℕ // v=columnSegment33T1024D9.data a})
    (part3 : {v : ℕ // v=columnSegment33T1536D9.data a})
    (part4 : {v : ℕ // v=columnSegment33T2048D9.data a})
    (part5 : {v : ℕ // v=columnSegment33T2560D9.data a})
    (part6 : {v : ℕ // v=columnSegment33T3072D9.data a})
    (part7 : {v : ℕ // v=columnSegment33T3584D9.data a})
    (part8 : {v : ℕ // v=columnSegment33T4096D9.data a})
    (part9 : {v : ℕ // v=columnSegment33T4608D9.data a})
    (part10 : {v : ℕ // v=columnSegment33T5120D9.data a})
    (part11 : {v : ℕ // v=columnSegment33T5632D9.data a})
    (part12 : {v : ℕ // v=columnSegment33T6144D9.data a})
    (part13 : {v : ℕ // v=columnSegment33T6656D9.data a})
    (part14 : {v : ℕ // v=columnSegment33T7168D9.data a})
    (part15 : {v : ℕ // v=columnSegment33T7680D9.data a})
    (part16 : {v : ℕ // v=columnSegment33T8192D9.data a})
    (part17 : {v : ℕ // v=columnSegment33T8704D9.data a})
    (part18 : {v : ℕ // v=columnSegment33T9216D9.data a})
    (part19 : {v : ℕ // v=columnSegment33T9728D9.data a})
    (part20 : {v : ℕ // v=columnSegment33T10240D9.data a})
    (part21 : {v : ℕ // v=columnSegment33T10752D9.data a})
    (part22 : {v : ℕ // v=columnSegment33T11264D9.data a})
    (part23 : {v : ℕ // v=columnSegment33T11776D9.data a})
    (part24 : {v : ℕ // v=columnSegment33T12288D9.data a})
    (part25 : {v : ℕ // v=columnSegment33T12800D9.data a})
    (part26 : {v : ℕ // v=columnSegment33T13312D9.data a})
    (part27 : {v : ℕ // v=columnSegment33T13824D9.data a})
    (part28 : {v : ℕ // v=columnSegment33T14336D9.data a})
    (part29 : {v : ℕ // v=columnSegment33T14848D9.data a})
    (part30 : {v : ℕ // v=columnSegment33T15360D9.data a})
    (part31 : {v : ℕ // v=columnSegment33T15872D9.data a})
    (part32 : {v : ℕ // v=columnSegment33T16384D9.data a})
    (part33 : {v : ℕ // v=columnSegment33T16896D9.data a}) : AtomColumn grid33 15 0 a :=
  (combineColumns (g:=grid33) (d:=14) (t:=0) (a:=a)
    (combineColumns (g:=grid33) (d:=13) (t:=0) (a:=a)
      (combineColumns (g:=grid33) (d:=12) (t:=0) (a:=a)
        (combineColumns (g:=grid33) (d:=11) (t:=0) (a:=a)
          (combineColumns (g:=grid33) (d:=10) (t:=0) (a:=a)
            (combineColumns (g:=grid33) (d:=9) (t:=0) (a:=a)
              (columnOfSource columnSegment33T0D9 ha part0)
              (columnOfSource columnSegment33T512D9 ha part1))
            (combineColumns (g:=grid33) (d:=9) (t:=1024) (a:=a)
              (columnOfSource columnSegment33T1024D9 ha part2)
              (columnOfSource columnSegment33T1536D9 ha part3)))
          (combineColumns (g:=grid33) (d:=10) (t:=2048) (a:=a)
            (combineColumns (g:=grid33) (d:=9) (t:=2048) (a:=a)
              (columnOfSource columnSegment33T2048D9 ha part4)
              (columnOfSource columnSegment33T2560D9 ha part5))
            (combineColumns (g:=grid33) (d:=9) (t:=3072) (a:=a)
              (columnOfSource columnSegment33T3072D9 ha part6)
              (columnOfSource columnSegment33T3584D9 ha part7))))
        (combineColumns (g:=grid33) (d:=11) (t:=4096) (a:=a)
          (combineColumns (g:=grid33) (d:=10) (t:=4096) (a:=a)
            (combineColumns (g:=grid33) (d:=9) (t:=4096) (a:=a)
              (columnOfSource columnSegment33T4096D9 ha part8)
              (columnOfSource columnSegment33T4608D9 ha part9))
            (combineColumns (g:=grid33) (d:=9) (t:=5120) (a:=a)
              (columnOfSource columnSegment33T5120D9 ha part10)
              (columnOfSource columnSegment33T5632D9 ha part11)))
          (combineColumns (g:=grid33) (d:=10) (t:=6144) (a:=a)
            (combineColumns (g:=grid33) (d:=9) (t:=6144) (a:=a)
              (columnOfSource columnSegment33T6144D9 ha part12)
              (columnOfSource columnSegment33T6656D9 ha part13))
            (combineColumns (g:=grid33) (d:=9) (t:=7168) (a:=a)
              (columnOfSource columnSegment33T7168D9 ha part14)
              (columnOfSource columnSegment33T7680D9 ha part15)))))
      (combineColumns (g:=grid33) (d:=12) (t:=8192) (a:=a)
        (combineColumns (g:=grid33) (d:=11) (t:=8192) (a:=a)
          (combineColumns (g:=grid33) (d:=10) (t:=8192) (a:=a)
            (combineColumns (g:=grid33) (d:=9) (t:=8192) (a:=a)
              (columnOfSource columnSegment33T8192D9 ha part16)
              (columnOfSource columnSegment33T8704D9 ha part17))
            (combineColumns (g:=grid33) (d:=9) (t:=9216) (a:=a)
              (columnOfSource columnSegment33T9216D9 ha part18)
              (columnOfSource columnSegment33T9728D9 ha part19)))
          (combineColumns (g:=grid33) (d:=10) (t:=10240) (a:=a)
            (combineColumns (g:=grid33) (d:=9) (t:=10240) (a:=a)
              (columnOfSource columnSegment33T10240D9 ha part20)
              (columnOfSource columnSegment33T10752D9 ha part21))
            (combineColumns (g:=grid33) (d:=9) (t:=11264) (a:=a)
              (columnOfSource columnSegment33T11264D9 ha part22)
              (columnOfSource columnSegment33T11776D9 ha part23))))
        (combineColumns (g:=grid33) (d:=11) (t:=12288) (a:=a)
          (combineColumns (g:=grid33) (d:=10) (t:=12288) (a:=a)
            (combineColumns (g:=grid33) (d:=9) (t:=12288) (a:=a)
              (columnOfSource columnSegment33T12288D9 ha part24)
              (columnOfSource columnSegment33T12800D9 ha part25))
            (combineColumns (g:=grid33) (d:=9) (t:=13312) (a:=a)
              (columnOfSource columnSegment33T13312D9 ha part26)
              (columnOfSource columnSegment33T13824D9 ha part27)))
          (combineColumns (g:=grid33) (d:=10) (t:=14336) (a:=a)
            (combineColumns (g:=grid33) (d:=9) (t:=14336) (a:=a)
              (columnOfSource columnSegment33T14336D9 ha part28)
              (columnOfSource columnSegment33T14848D9 ha part29))
            (combineColumns (g:=grid33) (d:=9) (t:=15360) (a:=a)
              (columnOfSource columnSegment33T15360D9 ha part30)
              (columnOfSource columnSegment33T15872D9 ha part31))))))
    (combineColumns (g:=grid33) (d:=13) (t:=16384) (a:=a)
      (combineColumns (g:=grid33) (d:=12) (t:=16384) (a:=a)
        (combineColumns (g:=grid33) (d:=11) (t:=16384) (a:=a)
          (combineColumns (g:=grid33) (d:=10) (t:=16384) (a:=a)
            (combineColumns (g:=grid33) (d:=9) (t:=16384) (a:=a)
              (columnOfSource columnSegment33T16384D9 ha part32)
              (columnOfSource columnSegment33T16896D9 ha part33))
            (emptyColumn (d:=10) (t:=17408) (a:=a) grid33 ha (by decide)))
          (emptyColumn (d:=11) (t:=18432) (a:=a) grid33 ha (by decide)))
        (emptyColumn (d:=12) (t:=20480) (a:=a) grid33 ha (by decide)))
      (emptyColumn (d:=13) (t:=24576) (a:=a) grid33 ha (by decide))))

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C1Details
end SourcePackedColumn33C1Details
open SourcePackedColumn33C1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part0 := savedNatural (columnSegment33T0D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part1 := savedNatural (columnSegment33T512D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part2 := savedNatural (columnSegment33T1024D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part3 := savedNatural (columnSegment33T1536D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part4 := savedNatural (columnSegment33T2048D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part5 := savedNatural (columnSegment33T2560D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part6 := savedNatural (columnSegment33T3072D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part7 := savedNatural (columnSegment33T3584D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part8 := savedNatural (columnSegment33T4096D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part9 := savedNatural (columnSegment33T4608D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part10 := savedNatural (columnSegment33T5120D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part11 := savedNatural (columnSegment33T5632D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part12 := savedNatural (columnSegment33T6144D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part13 := savedNatural (columnSegment33T6656D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part14 := savedNatural (columnSegment33T7168D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part15 := savedNatural (columnSegment33T7680D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part16 := savedNatural (columnSegment33T8192D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part17 := savedNatural (columnSegment33T8704D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part18 := savedNatural (columnSegment33T9216D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part19 := savedNatural (columnSegment33T9728D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part20 := savedNatural (columnSegment33T10240D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part21 := savedNatural (columnSegment33T10752D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part22 := savedNatural (columnSegment33T11264D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part23 := savedNatural (columnSegment33T11776D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part24 := savedNatural (columnSegment33T12288D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part25 := savedNatural (columnSegment33T12800D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part26 := savedNatural (columnSegment33T13312D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part27 := savedNatural (columnSegment33T13824D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part28 := savedNatural (columnSegment33T14336D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part29 := savedNatural (columnSegment33T14848D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part30 := savedNatural (columnSegment33T15360D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part31 := savedNatural (columnSegment33T15872D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part32 := savedNatural (columnSegment33T16384D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.part33 := savedNatural (columnSegment33T16896D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.assembled : AtomColumn grid33 15 0 2 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C1Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A2 : AtomColumn grid33 15 0 2 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C10Details
end SourcePackedColumn33C10Details
open SourcePackedColumn33C10Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part0 := savedNatural (columnSegment33T0D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part1 := savedNatural (columnSegment33T512D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part2 := savedNatural (columnSegment33T1024D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part3 := savedNatural (columnSegment33T1536D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part4 := savedNatural (columnSegment33T2048D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part5 := savedNatural (columnSegment33T2560D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part6 := savedNatural (columnSegment33T3072D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part7 := savedNatural (columnSegment33T3584D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part8 := savedNatural (columnSegment33T4096D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part9 := savedNatural (columnSegment33T4608D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part10 := savedNatural (columnSegment33T5120D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part11 := savedNatural (columnSegment33T5632D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part12 := savedNatural (columnSegment33T6144D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part13 := savedNatural (columnSegment33T6656D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part14 := savedNatural (columnSegment33T7168D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part15 := savedNatural (columnSegment33T7680D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part16 := savedNatural (columnSegment33T8192D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part17 := savedNatural (columnSegment33T8704D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part18 := savedNatural (columnSegment33T9216D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part19 := savedNatural (columnSegment33T9728D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part20 := savedNatural (columnSegment33T10240D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part21 := savedNatural (columnSegment33T10752D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part22 := savedNatural (columnSegment33T11264D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part23 := savedNatural (columnSegment33T11776D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part24 := savedNatural (columnSegment33T12288D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part25 := savedNatural (columnSegment33T12800D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part26 := savedNatural (columnSegment33T13312D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part27 := savedNatural (columnSegment33T13824D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part28 := savedNatural (columnSegment33T14336D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part29 := savedNatural (columnSegment33T14848D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part30 := savedNatural (columnSegment33T15360D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part31 := savedNatural (columnSegment33T15872D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part32 := savedNatural (columnSegment33T16384D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.part33 := savedNatural (columnSegment33T16896D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.assembled : AtomColumn grid33 15 0 17 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C10Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A17 : AtomColumn grid33 15 0 17 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C11Details
end SourcePackedColumn33C11Details
open SourcePackedColumn33C11Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part0 := savedNatural (columnSegment33T0D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part1 := savedNatural (columnSegment33T512D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part2 := savedNatural (columnSegment33T1024D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part3 := savedNatural (columnSegment33T1536D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part4 := savedNatural (columnSegment33T2048D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part5 := savedNatural (columnSegment33T2560D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part6 := savedNatural (columnSegment33T3072D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part7 := savedNatural (columnSegment33T3584D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part8 := savedNatural (columnSegment33T4096D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part9 := savedNatural (columnSegment33T4608D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part10 := savedNatural (columnSegment33T5120D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part11 := savedNatural (columnSegment33T5632D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part12 := savedNatural (columnSegment33T6144D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part13 := savedNatural (columnSegment33T6656D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part14 := savedNatural (columnSegment33T7168D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part15 := savedNatural (columnSegment33T7680D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part16 := savedNatural (columnSegment33T8192D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part17 := savedNatural (columnSegment33T8704D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part18 := savedNatural (columnSegment33T9216D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part19 := savedNatural (columnSegment33T9728D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part20 := savedNatural (columnSegment33T10240D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part21 := savedNatural (columnSegment33T10752D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part22 := savedNatural (columnSegment33T11264D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part23 := savedNatural (columnSegment33T11776D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part24 := savedNatural (columnSegment33T12288D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part25 := savedNatural (columnSegment33T12800D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part26 := savedNatural (columnSegment33T13312D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part27 := savedNatural (columnSegment33T13824D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part28 := savedNatural (columnSegment33T14336D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part29 := savedNatural (columnSegment33T14848D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part30 := savedNatural (columnSegment33T15360D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part31 := savedNatural (columnSegment33T15872D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part32 := savedNatural (columnSegment33T16384D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.part33 := savedNatural (columnSegment33T16896D9.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.assembled : AtomColumn grid33 15 0 19 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C11Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A19 : AtomColumn grid33 15 0 19 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C12Details
end SourcePackedColumn33C12Details
open SourcePackedColumn33C12Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part0 := savedNatural (columnSegment33T0D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part1 := savedNatural (columnSegment33T512D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part2 := savedNatural (columnSegment33T1024D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part3 := savedNatural (columnSegment33T1536D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part4 := savedNatural (columnSegment33T2048D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part5 := savedNatural (columnSegment33T2560D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part6 := savedNatural (columnSegment33T3072D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part7 := savedNatural (columnSegment33T3584D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part8 := savedNatural (columnSegment33T4096D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part9 := savedNatural (columnSegment33T4608D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part10 := savedNatural (columnSegment33T5120D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part11 := savedNatural (columnSegment33T5632D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part12 := savedNatural (columnSegment33T6144D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part13 := savedNatural (columnSegment33T6656D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part14 := savedNatural (columnSegment33T7168D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part15 := savedNatural (columnSegment33T7680D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part16 := savedNatural (columnSegment33T8192D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part17 := savedNatural (columnSegment33T8704D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part18 := savedNatural (columnSegment33T9216D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part19 := savedNatural (columnSegment33T9728D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part20 := savedNatural (columnSegment33T10240D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part21 := savedNatural (columnSegment33T10752D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part22 := savedNatural (columnSegment33T11264D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part23 := savedNatural (columnSegment33T11776D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part24 := savedNatural (columnSegment33T12288D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part25 := savedNatural (columnSegment33T12800D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part26 := savedNatural (columnSegment33T13312D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part27 := savedNatural (columnSegment33T13824D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part28 := savedNatural (columnSegment33T14336D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part29 := savedNatural (columnSegment33T14848D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part30 := savedNatural (columnSegment33T15360D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part31 := savedNatural (columnSegment33T15872D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part32 := savedNatural (columnSegment33T16384D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.part33 := savedNatural (columnSegment33T16896D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.assembled : AtomColumn grid33 15 0 20 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C12Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A20 : AtomColumn grid33 15 0 20 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C14Details
end SourcePackedColumn33C14Details
open SourcePackedColumn33C14Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part0 := savedNatural (columnSegment33T0D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part1 := savedNatural (columnSegment33T512D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part2 := savedNatural (columnSegment33T1024D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part3 := savedNatural (columnSegment33T1536D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part4 := savedNatural (columnSegment33T2048D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part5 := savedNatural (columnSegment33T2560D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part6 := savedNatural (columnSegment33T3072D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part7 := savedNatural (columnSegment33T3584D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part8 := savedNatural (columnSegment33T4096D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part9 := savedNatural (columnSegment33T4608D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part10 := savedNatural (columnSegment33T5120D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part11 := savedNatural (columnSegment33T5632D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part12 := savedNatural (columnSegment33T6144D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part13 := savedNatural (columnSegment33T6656D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part14 := savedNatural (columnSegment33T7168D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part15 := savedNatural (columnSegment33T7680D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part16 := savedNatural (columnSegment33T8192D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part17 := savedNatural (columnSegment33T8704D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part18 := savedNatural (columnSegment33T9216D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part19 := savedNatural (columnSegment33T9728D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part20 := savedNatural (columnSegment33T10240D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part21 := savedNatural (columnSegment33T10752D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part22 := savedNatural (columnSegment33T11264D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part23 := savedNatural (columnSegment33T11776D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part24 := savedNatural (columnSegment33T12288D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part25 := savedNatural (columnSegment33T12800D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part26 := savedNatural (columnSegment33T13312D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part27 := savedNatural (columnSegment33T13824D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part28 := savedNatural (columnSegment33T14336D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part29 := savedNatural (columnSegment33T14848D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part30 := savedNatural (columnSegment33T15360D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part31 := savedNatural (columnSegment33T15872D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part32 := savedNatural (columnSegment33T16384D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.part33 := savedNatural (columnSegment33T16896D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.assembled : AtomColumn grid33 15 0 25 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C14Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A25 : AtomColumn grid33 15 0 25 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C17Details
end SourcePackedColumn33C17Details
open SourcePackedColumn33C17Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part0 := savedNatural (columnSegment33T0D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part1 := savedNatural (columnSegment33T512D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part2 := savedNatural (columnSegment33T1024D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part3 := savedNatural (columnSegment33T1536D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part4 := savedNatural (columnSegment33T2048D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part5 := savedNatural (columnSegment33T2560D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part6 := savedNatural (columnSegment33T3072D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part7 := savedNatural (columnSegment33T3584D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part8 := savedNatural (columnSegment33T4096D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part9 := savedNatural (columnSegment33T4608D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part10 := savedNatural (columnSegment33T5120D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part11 := savedNatural (columnSegment33T5632D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part12 := savedNatural (columnSegment33T6144D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part13 := savedNatural (columnSegment33T6656D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part14 := savedNatural (columnSegment33T7168D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part15 := savedNatural (columnSegment33T7680D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part16 := savedNatural (columnSegment33T8192D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part17 := savedNatural (columnSegment33T8704D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part18 := savedNatural (columnSegment33T9216D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part19 := savedNatural (columnSegment33T9728D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part20 := savedNatural (columnSegment33T10240D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part21 := savedNatural (columnSegment33T10752D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part22 := savedNatural (columnSegment33T11264D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part23 := savedNatural (columnSegment33T11776D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part24 := savedNatural (columnSegment33T12288D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part25 := savedNatural (columnSegment33T12800D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part26 := savedNatural (columnSegment33T13312D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part27 := savedNatural (columnSegment33T13824D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part28 := savedNatural (columnSegment33T14336D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part29 := savedNatural (columnSegment33T14848D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part30 := savedNatural (columnSegment33T15360D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part31 := savedNatural (columnSegment33T15872D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part32 := savedNatural (columnSegment33T16384D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.part33 := savedNatural (columnSegment33T16896D9.data 29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.assembled : AtomColumn grid33 15 0 29 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C17Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A29 : AtomColumn grid33 15 0 29 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C18Details
end SourcePackedColumn33C18Details
open SourcePackedColumn33C18Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part0 := savedNatural (columnSegment33T0D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part1 := savedNatural (columnSegment33T512D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part2 := savedNatural (columnSegment33T1024D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part3 := savedNatural (columnSegment33T1536D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part4 := savedNatural (columnSegment33T2048D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part5 := savedNatural (columnSegment33T2560D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part6 := savedNatural (columnSegment33T3072D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part7 := savedNatural (columnSegment33T3584D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part8 := savedNatural (columnSegment33T4096D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part9 := savedNatural (columnSegment33T4608D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part10 := savedNatural (columnSegment33T5120D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part11 := savedNatural (columnSegment33T5632D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part12 := savedNatural (columnSegment33T6144D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part13 := savedNatural (columnSegment33T6656D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part14 := savedNatural (columnSegment33T7168D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part15 := savedNatural (columnSegment33T7680D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part16 := savedNatural (columnSegment33T8192D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part17 := savedNatural (columnSegment33T8704D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part18 := savedNatural (columnSegment33T9216D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part19 := savedNatural (columnSegment33T9728D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part20 := savedNatural (columnSegment33T10240D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part21 := savedNatural (columnSegment33T10752D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part22 := savedNatural (columnSegment33T11264D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part23 := savedNatural (columnSegment33T11776D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part24 := savedNatural (columnSegment33T12288D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part25 := savedNatural (columnSegment33T12800D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part26 := savedNatural (columnSegment33T13312D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part27 := savedNatural (columnSegment33T13824D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part28 := savedNatural (columnSegment33T14336D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part29 := savedNatural (columnSegment33T14848D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part30 := savedNatural (columnSegment33T15360D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part31 := savedNatural (columnSegment33T15872D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part32 := savedNatural (columnSegment33T16384D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.part33 := savedNatural (columnSegment33T16896D9.data 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.assembled : AtomColumn grid33 15 0 31 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C18Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A31 : AtomColumn grid33 15 0 31 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C19Details
end SourcePackedColumn33C19Details
open SourcePackedColumn33C19Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part0 := savedNatural (columnSegment33T0D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part1 := savedNatural (columnSegment33T512D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part2 := savedNatural (columnSegment33T1024D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part3 := savedNatural (columnSegment33T1536D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part4 := savedNatural (columnSegment33T2048D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part5 := savedNatural (columnSegment33T2560D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part6 := savedNatural (columnSegment33T3072D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part7 := savedNatural (columnSegment33T3584D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part8 := savedNatural (columnSegment33T4096D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part9 := savedNatural (columnSegment33T4608D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part10 := savedNatural (columnSegment33T5120D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part11 := savedNatural (columnSegment33T5632D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part12 := savedNatural (columnSegment33T6144D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part13 := savedNatural (columnSegment33T6656D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part14 := savedNatural (columnSegment33T7168D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part15 := savedNatural (columnSegment33T7680D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part16 := savedNatural (columnSegment33T8192D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part17 := savedNatural (columnSegment33T8704D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part18 := savedNatural (columnSegment33T9216D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part19 := savedNatural (columnSegment33T9728D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part20 := savedNatural (columnSegment33T10240D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part21 := savedNatural (columnSegment33T10752D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part22 := savedNatural (columnSegment33T11264D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part23 := savedNatural (columnSegment33T11776D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part24 := savedNatural (columnSegment33T12288D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part25 := savedNatural (columnSegment33T12800D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part26 := savedNatural (columnSegment33T13312D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part27 := savedNatural (columnSegment33T13824D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part28 := savedNatural (columnSegment33T14336D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part29 := savedNatural (columnSegment33T14848D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part30 := savedNatural (columnSegment33T15360D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part31 := savedNatural (columnSegment33T15872D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part32 := savedNatural (columnSegment33T16384D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.part33 := savedNatural (columnSegment33T16896D9.data 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.assembled : AtomColumn grid33 15 0 32 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C19Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A32 : AtomColumn grid33 15 0 32 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C3Details
end SourcePackedColumn33C3Details
open SourcePackedColumn33C3Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part0 := savedNatural (columnSegment33T0D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part1 := savedNatural (columnSegment33T512D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part2 := savedNatural (columnSegment33T1024D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part3 := savedNatural (columnSegment33T1536D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part4 := savedNatural (columnSegment33T2048D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part5 := savedNatural (columnSegment33T2560D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part6 := savedNatural (columnSegment33T3072D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part7 := savedNatural (columnSegment33T3584D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part8 := savedNatural (columnSegment33T4096D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part9 := savedNatural (columnSegment33T4608D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part10 := savedNatural (columnSegment33T5120D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part11 := savedNatural (columnSegment33T5632D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part12 := savedNatural (columnSegment33T6144D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part13 := savedNatural (columnSegment33T6656D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part14 := savedNatural (columnSegment33T7168D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part15 := savedNatural (columnSegment33T7680D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part16 := savedNatural (columnSegment33T8192D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part17 := savedNatural (columnSegment33T8704D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part18 := savedNatural (columnSegment33T9216D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part19 := savedNatural (columnSegment33T9728D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part20 := savedNatural (columnSegment33T10240D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part21 := savedNatural (columnSegment33T10752D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part22 := savedNatural (columnSegment33T11264D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part23 := savedNatural (columnSegment33T11776D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part24 := savedNatural (columnSegment33T12288D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part25 := savedNatural (columnSegment33T12800D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part26 := savedNatural (columnSegment33T13312D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part27 := savedNatural (columnSegment33T13824D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part28 := savedNatural (columnSegment33T14336D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part29 := savedNatural (columnSegment33T14848D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part30 := savedNatural (columnSegment33T15360D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part31 := savedNatural (columnSegment33T15872D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part32 := savedNatural (columnSegment33T16384D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.part33 := savedNatural (columnSegment33T16896D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.assembled : AtomColumn grid33 15 0 5 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C3Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A5 : AtomColumn grid33 15 0 5 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C4Details
end SourcePackedColumn33C4Details
open SourcePackedColumn33C4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part0 := savedNatural (columnSegment33T0D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part1 := savedNatural (columnSegment33T512D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part2 := savedNatural (columnSegment33T1024D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part3 := savedNatural (columnSegment33T1536D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part4 := savedNatural (columnSegment33T2048D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part5 := savedNatural (columnSegment33T2560D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part6 := savedNatural (columnSegment33T3072D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part7 := savedNatural (columnSegment33T3584D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part8 := savedNatural (columnSegment33T4096D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part9 := savedNatural (columnSegment33T4608D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part10 := savedNatural (columnSegment33T5120D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part11 := savedNatural (columnSegment33T5632D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part12 := savedNatural (columnSegment33T6144D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part13 := savedNatural (columnSegment33T6656D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part14 := savedNatural (columnSegment33T7168D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part15 := savedNatural (columnSegment33T7680D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part16 := savedNatural (columnSegment33T8192D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part17 := savedNatural (columnSegment33T8704D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part18 := savedNatural (columnSegment33T9216D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part19 := savedNatural (columnSegment33T9728D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part20 := savedNatural (columnSegment33T10240D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part21 := savedNatural (columnSegment33T10752D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part22 := savedNatural (columnSegment33T11264D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part23 := savedNatural (columnSegment33T11776D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part24 := savedNatural (columnSegment33T12288D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part25 := savedNatural (columnSegment33T12800D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part26 := savedNatural (columnSegment33T13312D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part27 := savedNatural (columnSegment33T13824D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part28 := savedNatural (columnSegment33T14336D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part29 := savedNatural (columnSegment33T14848D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part30 := savedNatural (columnSegment33T15360D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part31 := savedNatural (columnSegment33T15872D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part32 := savedNatural (columnSegment33T16384D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.part33 := savedNatural (columnSegment33T16896D9.data 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.assembled : AtomColumn grid33 15 0 7 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C4Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A7 : AtomColumn grid33 15 0 7 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C6Details
end SourcePackedColumn33C6Details
open SourcePackedColumn33C6Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part0 := savedNatural (columnSegment33T0D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part1 := savedNatural (columnSegment33T512D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part2 := savedNatural (columnSegment33T1024D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part3 := savedNatural (columnSegment33T1536D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part4 := savedNatural (columnSegment33T2048D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part5 := savedNatural (columnSegment33T2560D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part6 := savedNatural (columnSegment33T3072D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part7 := savedNatural (columnSegment33T3584D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part8 := savedNatural (columnSegment33T4096D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part9 := savedNatural (columnSegment33T4608D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part10 := savedNatural (columnSegment33T5120D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part11 := savedNatural (columnSegment33T5632D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part12 := savedNatural (columnSegment33T6144D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part13 := savedNatural (columnSegment33T6656D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part14 := savedNatural (columnSegment33T7168D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part15 := savedNatural (columnSegment33T7680D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part16 := savedNatural (columnSegment33T8192D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part17 := savedNatural (columnSegment33T8704D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part18 := savedNatural (columnSegment33T9216D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part19 := savedNatural (columnSegment33T9728D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part20 := savedNatural (columnSegment33T10240D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part21 := savedNatural (columnSegment33T10752D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part22 := savedNatural (columnSegment33T11264D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part23 := savedNatural (columnSegment33T11776D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part24 := savedNatural (columnSegment33T12288D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part25 := savedNatural (columnSegment33T12800D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part26 := savedNatural (columnSegment33T13312D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part27 := savedNatural (columnSegment33T13824D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part28 := savedNatural (columnSegment33T14336D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part29 := savedNatural (columnSegment33T14848D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part30 := savedNatural (columnSegment33T15360D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part31 := savedNatural (columnSegment33T15872D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part32 := savedNatural (columnSegment33T16384D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.part33 := savedNatural (columnSegment33T16896D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.assembled : AtomColumn grid33 15 0 10 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C6Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A10 : AtomColumn grid33 15 0 10 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C8Details
end SourcePackedColumn33C8Details
open SourcePackedColumn33C8Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part0 := savedNatural (columnSegment33T0D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part1 := savedNatural (columnSegment33T512D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part2 := savedNatural (columnSegment33T1024D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part3 := savedNatural (columnSegment33T1536D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part4 := savedNatural (columnSegment33T2048D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part5 := savedNatural (columnSegment33T2560D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part6 := savedNatural (columnSegment33T3072D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part7 := savedNatural (columnSegment33T3584D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part8 := savedNatural (columnSegment33T4096D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part9 := savedNatural (columnSegment33T4608D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part10 := savedNatural (columnSegment33T5120D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part11 := savedNatural (columnSegment33T5632D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part12 := savedNatural (columnSegment33T6144D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part13 := savedNatural (columnSegment33T6656D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part14 := savedNatural (columnSegment33T7168D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part15 := savedNatural (columnSegment33T7680D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part16 := savedNatural (columnSegment33T8192D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part17 := savedNatural (columnSegment33T8704D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part18 := savedNatural (columnSegment33T9216D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part19 := savedNatural (columnSegment33T9728D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part20 := savedNatural (columnSegment33T10240D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part21 := savedNatural (columnSegment33T10752D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part22 := savedNatural (columnSegment33T11264D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part23 := savedNatural (columnSegment33T11776D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part24 := savedNatural (columnSegment33T12288D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part25 := savedNatural (columnSegment33T12800D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part26 := savedNatural (columnSegment33T13312D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part27 := savedNatural (columnSegment33T13824D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part28 := savedNatural (columnSegment33T14336D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part29 := savedNatural (columnSegment33T14848D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part30 := savedNatural (columnSegment33T15360D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part31 := savedNatural (columnSegment33T15872D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part32 := savedNatural (columnSegment33T16384D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.part33 := savedNatural (columnSegment33T16896D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.assembled : AtomColumn grid33 15 0 14 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C8Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A14 : AtomColumn grid33 15 0 14 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn33C9Details
end SourcePackedColumn33C9Details
open SourcePackedColumn33C9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part0 := savedNatural (columnSegment33T0D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part1 := savedNatural (columnSegment33T512D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part2 := savedNatural (columnSegment33T1024D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part3 := savedNatural (columnSegment33T1536D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part4 := savedNatural (columnSegment33T2048D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part5 := savedNatural (columnSegment33T2560D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part6 := savedNatural (columnSegment33T3072D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part7 := savedNatural (columnSegment33T3584D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part8 := savedNatural (columnSegment33T4096D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part9 := savedNatural (columnSegment33T4608D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part10 := savedNatural (columnSegment33T5120D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part11 := savedNatural (columnSegment33T5632D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part12 := savedNatural (columnSegment33T6144D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part13 := savedNatural (columnSegment33T6656D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part14 := savedNatural (columnSegment33T7168D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part15 := savedNatural (columnSegment33T7680D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part16 := savedNatural (columnSegment33T8192D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part17 := savedNatural (columnSegment33T8704D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part18 := savedNatural (columnSegment33T9216D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part19 := savedNatural (columnSegment33T9728D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part20 := savedNatural (columnSegment33T10240D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part21 := savedNatural (columnSegment33T10752D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part22 := savedNatural (columnSegment33T11264D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part23 := savedNatural (columnSegment33T11776D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part24 := savedNatural (columnSegment33T12288D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part25 := savedNatural (columnSegment33T12800D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part26 := savedNatural (columnSegment33T13312D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part27 := savedNatural (columnSegment33T13824D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part28 := savedNatural (columnSegment33T14336D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part29 := savedNatural (columnSegment33T14848D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part30 := savedNatural (columnSegment33T15360D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part31 := savedNatural (columnSegment33T15872D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part32 := savedNatural (columnSegment33T16384D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.part33 := savedNatural (columnSegment33T16896D9.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.assembled : AtomColumn grid33 15 0 16 :=
  assembleSegments33 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn33C9Details.numeral := savedNatural assembled.data

noncomputable def compactColumn33A16 : AtomColumn grid33 15 0 16 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

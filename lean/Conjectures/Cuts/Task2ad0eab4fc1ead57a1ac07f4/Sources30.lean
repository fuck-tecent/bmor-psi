import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources105
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources126
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources18
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources23
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources26
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources28
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources29
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P0S0K2False :=
  binFromStream9 savedRow9_2 1 0 0 false (by decide) (savedNatural (streamBinSample9 savedRow9_2 1 0 0 false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P0S0K2True :=
  binFromStream9 savedRow9_2 1 0 0 true (by decide) (savedNatural (streamBinSample9 savedRow9_2 1 0 0 true))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C4P0S0K2False :=
  binFromStream9 savedRow9_2 4 0 0 false (by decide) (savedNatural (streamBinSample9 savedRow9_2 4 0 0 false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C4P0S0K2True :=
  binFromStream9 savedRow9_2 4 0 0 true (by decide) (savedNatural (streamBinSample9 savedRow9_2 4 0 0 true))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P0S0K1False :=
  binFromStream9 savedRow9_1 5 0 0 false (by decide) (savedNatural (streamBinSample9 savedRow9_1 5 0 0 false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P0S0K1True :=
  binFromStream9 savedRow9_1 5 0 0 true (by decide) (savedNatural (streamBinSample9 savedRow9_1 5 0 0 true))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P0S0K2False :=
  binFromStream9 savedRow9_2 5 0 0 false (by decide) (savedNatural (streamBinSample9 savedRow9_2 5 0 0 false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C5P0S0K2True :=
  binFromStream9 savedRow9_2 5 0 0 true (by decide) (savedNatural (streamBinSample9 savedRow9_2 5 0 0 true))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def columnSegment49T0D9 : AtomSource grid49 9 0 :=
  (sourceJoin (sourceJoin (sourceJoin published49T0 published49T64) (sourceJoin published49T128 published49T192)) (sourceJoin (sourceJoin published49T256 published49T320) (sourceJoin published49T384 published49T448)))

noncomputable def columnSegment49T512D9 : AtomSource grid49 9 512 :=
  (sourceJoin (sourceJoin (sourceJoin published49T512 published49T576) (sourceJoin published49T640 published49T704)) (sourceJoin (sourceJoin published49T768 published49T832) (sourceJoin published49T896 published49T960)))

noncomputable def columnSegment49T0D10 : AtomSource grid49 10 0 :=
  (sourceJoin columnSegment49T0D9 columnSegment49T512D9)

noncomputable def columnSegment49T1024D9 : AtomSource grid49 9 1024 :=
  (sourceJoin (sourceJoin (sourceJoin published49T1024 published49T1088) (sourceJoin published49T1152 published49T1216)) (sourceJoin (sourceJoin published49T1280 published49T1344) (sourceJoin published49T1408 published49T1472)))

noncomputable def columnSegment49T1536D9 : AtomSource grid49 9 1536 :=
  (sourceJoin (sourceJoin (sourceJoin published49T1536 published49T1600) (sourceJoin published49T1664 published49T1728)) (sourceJoin (sourceJoin published49T1792 published49T1856) (sourceJoin published49T1920 published49T1984)))

noncomputable def columnSegment49T1024D10 : AtomSource grid49 10 1024 :=
  (sourceJoin columnSegment49T1024D9 columnSegment49T1536D9)

noncomputable def columnSegment49T0D11 : AtomSource grid49 11 0 :=
  (sourceJoin columnSegment49T0D10 columnSegment49T1024D10)

noncomputable def columnSegment49T2048D9 : AtomSource grid49 9 2048 :=
  (sourceJoin (sourceJoin (sourceJoin published49T2048 published49T2112) (sourceJoin published49T2176 published49T2240)) (sourceJoin (sourceJoin published49T2304 published49T2368) (sourceJoin published49T2432 published49T2496)))

noncomputable def columnSegment49T2560D9 : AtomSource grid49 9 2560 :=
  (sourceJoin (sourceJoin (sourceJoin published49T2560 published49T2624) (sourceJoin published49T2688 published49T2752)) (sourceJoin (sourceJoin published49T2816 published49T2880) (sourceJoin published49T2944 published49T3008)))

noncomputable def columnSegment49T2048D10 : AtomSource grid49 10 2048 :=
  (sourceJoin columnSegment49T2048D9 columnSegment49T2560D9)

noncomputable def columnSegment49T3072D9 : AtomSource grid49 9 3072 :=
  (sourceJoin (sourceJoin (sourceJoin published49T3072 published49T3136) (sourceJoin published49T3200 published49T3264)) (sourceJoin (sourceJoin published49T3328 published49T3392) (sourceJoin published49T3456 published49T3520)))

noncomputable def columnSegment49T3584D9 : AtomSource grid49 9 3584 :=
  (sourceJoin (sourceJoin (sourceJoin published49T3584 published49T3648) (sourceJoin published49T3712 published49T3776)) (sourceJoin (sourceJoin published49T3840 published49T3904) (sourceJoin published49T3968 published49T4032)))

noncomputable def columnSegment49T3072D10 : AtomSource grid49 10 3072 :=
  (sourceJoin columnSegment49T3072D9 columnSegment49T3584D9)

noncomputable def columnSegment49T2048D11 : AtomSource grid49 11 2048 :=
  (sourceJoin columnSegment49T2048D10 columnSegment49T3072D10)

noncomputable def columnSegment49T0D12 : AtomSource grid49 12 0 :=
  (sourceJoin columnSegment49T0D11 columnSegment49T2048D11)

noncomputable def columnSegment49T4096D9 : AtomSource grid49 9 4096 :=
  (sourceJoin (sourceJoin (sourceJoin published49T4096 published49T4160) (sourceJoin published49T4224 published49T4288)) (sourceJoin (sourceJoin published49T4352 published49T4416) (sourceJoin published49T4480 published49T4544)))

noncomputable def columnSegment49T4608D9 : AtomSource grid49 9 4608 :=
  (sourceJoin (sourceJoin (sourceJoin published49T4608 published49T4672) (sourceJoin published49T4736 published49T4800)) (sourceJoin (sourceJoin published49T4864 published49T4928) (sourceJoin published49T4992 published49T5056)))

noncomputable def columnSegment49T4096D10 : AtomSource grid49 10 4096 :=
  (sourceJoin columnSegment49T4096D9 columnSegment49T4608D9)

noncomputable def columnSegment49T5120D9 : AtomSource grid49 9 5120 :=
  (sourceJoin (sourceJoin (sourceJoin published49T5120 published49T5184) (sourceJoin published49T5248 published49T5312)) (sourceJoin (sourceJoin published49T5376 published49T5440) (sourceJoin published49T5504 published49T5568)))

noncomputable def columnSegment49T5632D9 : AtomSource grid49 9 5632 :=
  (sourceJoin (sourceJoin (sourceJoin published49T5632 published49T5696) (sourceJoin published49T5760 published49T5824)) (sourceJoin (sourceJoin published49T5888 published49T5952) (sourceJoin published49T6016 published49T6080)))

noncomputable def columnSegment49T5120D10 : AtomSource grid49 10 5120 :=
  (sourceJoin columnSegment49T5120D9 columnSegment49T5632D9)

noncomputable def columnSegment49T4096D11 : AtomSource grid49 11 4096 :=
  (sourceJoin columnSegment49T4096D10 columnSegment49T5120D10)

noncomputable def columnSegment49T6144D9 : AtomSource grid49 9 6144 :=
  (sourceJoin (sourceJoin (sourceJoin published49T6144 published49T6208) (sourceJoin published49T6272 published49T6336)) (sourceJoin (sourceJoin published49T6400 published49T6464) (sourceJoin published49T6528 published49T6592)))

noncomputable def columnSegment49T6656D9 : AtomSource grid49 9 6656 :=
  (sourceJoin (sourceJoin (sourceJoin published49T6656 published49T6720) (sourceJoin published49T6784 published49T6848)) (sourceJoin (sourceJoin published49T6912 published49T6976) (sourceJoin published49T7040 published49T7104)))

noncomputable def columnSegment49T6144D10 : AtomSource grid49 10 6144 :=
  (sourceJoin columnSegment49T6144D9 columnSegment49T6656D9)

noncomputable def columnSegment49T7168D9 : AtomSource grid49 9 7168 :=
  (sourceJoin (sourceJoin (sourceJoin published49T7168 published49T7232) (sourceJoin published49T7296 published49T7360)) (sourceJoin (sourceJoin published49T7424 published49T7488) (sourceJoin published49T7552 published49T7616)))

noncomputable def columnSegment49T7680D9 : AtomSource grid49 9 7680 :=
  (sourceJoin (sourceJoin (sourceJoin published49T7680 published49T7744) (sourceJoin published49T7808 published49T7872)) (sourceJoin (sourceJoin published49T7936 published49T8000) (sourceJoin published49T8064 published49T8128)))

noncomputable def columnSegment49T7168D10 : AtomSource grid49 10 7168 :=
  (sourceJoin columnSegment49T7168D9 columnSegment49T7680D9)

noncomputable def columnSegment49T6144D11 : AtomSource grid49 11 6144 :=
  (sourceJoin columnSegment49T6144D10 columnSegment49T7168D10)

noncomputable def columnSegment49T4096D12 : AtomSource grid49 12 4096 :=
  (sourceJoin columnSegment49T4096D11 columnSegment49T6144D11)

noncomputable def columnSegment49T0D13 : AtomSource grid49 13 0 :=
  (sourceJoin columnSegment49T0D12 columnSegment49T4096D12)

noncomputable def columnSegment49T8192D9 : AtomSource grid49 9 8192 :=
  (sourceJoin (sourceJoin (sourceJoin published49T8192 published49T8256) (sourceJoin published49T8320 published49T8384)) (sourceJoin (sourceJoin published49T8448 published49T8512) (sourceJoin published49T8576 published49T8640)))

noncomputable def columnSegment49T8704D9 : AtomSource grid49 9 8704 :=
  (sourceJoin (sourceJoin (sourceJoin published49T8704 published49T8768) (sourceJoin published49T8832 published49T8896)) (sourceJoin (sourceJoin published49T8960 published49T9024) (sourceJoin published49T9088 published49T9152)))

noncomputable def columnSegment49T8192D10 : AtomSource grid49 10 8192 :=
  (sourceJoin columnSegment49T8192D9 columnSegment49T8704D9)

noncomputable def columnSegment49T9216D9 : AtomSource grid49 9 9216 :=
  (sourceJoin (sourceJoin (sourceJoin published49T9216 published49T9280) (sourceJoin published49T9344 published49T9408)) (sourceJoin (sourceJoin published49T9472 published49T9536) (sourceJoin published49T9600 published49T9664)))

noncomputable def columnSegment49T9728D9 : AtomSource grid49 9 9728 :=
  (sourceJoin (sourceJoin (sourceJoin published49T9728 published49T9792) (sourceJoin published49T9856 published49T9920)) (sourceJoin (sourceJoin published49T9984 published49T10048) (sourceJoin published49T10112 published49T10176)))

noncomputable def columnSegment49T9216D10 : AtomSource grid49 10 9216 :=
  (sourceJoin columnSegment49T9216D9 columnSegment49T9728D9)

noncomputable def columnSegment49T8192D11 : AtomSource grid49 11 8192 :=
  (sourceJoin columnSegment49T8192D10 columnSegment49T9216D10)

noncomputable def columnSegment49T10240D9 : AtomSource grid49 9 10240 :=
  (sourceJoin (sourceJoin (sourceJoin published49T10240 published49T10304) (sourceJoin published49T10368 published49T10432)) (sourceJoin (sourceJoin published49T10496 published49T10560) (sourceJoin published49T10624 published49T10688)))

noncomputable def columnSegment49T10752D9 : AtomSource grid49 9 10752 :=
  (sourceJoin (sourceJoin (sourceJoin published49T10752 published49T10816) (sourceJoin published49T10880 published49T10944)) (sourceJoin (sourceJoin published49T11008 published49T11072) (sourceJoin published49T11136 published49T11200)))

noncomputable def columnSegment49T10240D10 : AtomSource grid49 10 10240 :=
  (sourceJoin columnSegment49T10240D9 columnSegment49T10752D9)

noncomputable def columnSegment49T11264D9 : AtomSource grid49 9 11264 :=
  (sourceJoin (sourceJoin (sourceJoin published49T11264 published49T11328) (sourceJoin published49T11392 published49T11456)) (sourceJoin (sourceJoin published49T11520 published49T11584) (sourceJoin published49T11648 published49T11712)))

noncomputable def columnSegment49T11776D9 : AtomSource grid49 9 11776 :=
  (sourceJoin (sourceJoin (sourceJoin published49T11776 published49T11840) (sourceJoin published49T11904 published49T11968)) (sourceJoin (sourceJoin published49T12032 published49T12096) (sourceJoin published49T12160 published49T12224)))

noncomputable def columnSegment49T11264D10 : AtomSource grid49 10 11264 :=
  (sourceJoin columnSegment49T11264D9 columnSegment49T11776D9)

noncomputable def columnSegment49T10240D11 : AtomSource grid49 11 10240 :=
  (sourceJoin columnSegment49T10240D10 columnSegment49T11264D10)

noncomputable def columnSegment49T8192D12 : AtomSource grid49 12 8192 :=
  (sourceJoin columnSegment49T8192D11 columnSegment49T10240D11)

noncomputable def columnSegment49T12288D9 : AtomSource grid49 9 12288 :=
  (sourceJoin (sourceJoin (sourceJoin published49T12288 published49T12352) (sourceJoin published49T12416 published49T12480)) (sourceJoin (sourceJoin published49T12544 published49T12608) (sourceJoin published49T12672 published49T12736)))

noncomputable def columnSegment49T12800D9 : AtomSource grid49 9 12800 :=
  (sourceJoin (sourceJoin (sourceJoin published49T12800 published49T12864) (sourceJoin published49T12928 published49T12992)) (sourceJoin (sourceJoin published49T13056 published49T13120) (sourceJoin published49T13184 published49T13248)))

noncomputable def columnSegment49T12288D10 : AtomSource grid49 10 12288 :=
  (sourceJoin columnSegment49T12288D9 columnSegment49T12800D9)

noncomputable def columnSegment49T13312D9 : AtomSource grid49 9 13312 :=
  (sourceJoin (sourceJoin (sourceJoin published49T13312 published49T13376) (sourceJoin published49T13440 published49T13504)) (sourceJoin (sourceJoin published49T13568 published49T13632) (sourceJoin published49T13696 published49T13760)))

noncomputable def columnSegment49T13824D9 : AtomSource grid49 9 13824 :=
  (sourceJoin (sourceJoin (sourceJoin published49T13824 published49T13888) (sourceJoin published49T13952 published49T14016)) (sourceJoin (sourceJoin published49T14080 published49T14144) (sourceJoin published49T14208 published49T14272)))

noncomputable def columnSegment49T13312D10 : AtomSource grid49 10 13312 :=
  (sourceJoin columnSegment49T13312D9 columnSegment49T13824D9)

noncomputable def columnSegment49T12288D11 : AtomSource grid49 11 12288 :=
  (sourceJoin columnSegment49T12288D10 columnSegment49T13312D10)

noncomputable def columnSegment49T14336D9 : AtomSource grid49 9 14336 :=
  (sourceJoin (sourceJoin (sourceJoin published49T14336 published49T14400) (sourceJoin published49T14464 published49T14528)) (sourceJoin (sourceJoin published49T14592 published49T14656) (sourceJoin published49T14720 published49T14784)))

noncomputable def columnSegment49T14848D9 : AtomSource grid49 9 14848 :=
  (sourceJoin (sourceJoin (sourceJoin published49T14848 published49T14912) (sourceJoin published49T14976 published49T15040)) (sourceJoin (sourceJoin published49T15104 published49T15168) (sourceJoin published49T15232 published49T15296)))

noncomputable def columnSegment49T14336D10 : AtomSource grid49 10 14336 :=
  (sourceJoin columnSegment49T14336D9 columnSegment49T14848D9)

noncomputable def columnSegment49T15360D9 : AtomSource grid49 9 15360 :=
  (sourceJoin (sourceJoin (sourceJoin published49T15360 published49T15424) (sourceJoin published49T15488 published49T15552)) (sourceJoin (sourceJoin published49T15616 (sourceJoin published49T15680 published49T15712)) (sourceJoin (sourceJoin published49T15744 published49T15776) (sourceJoin published49T15808 published49T15840))))

noncomputable def columnSegment49T15872D9 : AtomSource grid49 9 15872 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin published49T15872 published49T15904) (sourceJoin published49T15936 published49T15968)) (sourceJoin (sourceJoin published49T16000 published49T16032) (sourceJoin published49T16064 published49T16096))) (sourceJoin (sourceJoin (sourceJoin published49T16128 published49T16160) (sourceJoin published49T16192 published49T16224)) (sourceJoin (sourceJoin published49T16256 published49T16288) (sourceJoin published49T16320 published49T16352))))

noncomputable def columnSegment49T15360D10 : AtomSource grid49 10 15360 :=
  (sourceJoin columnSegment49T15360D9 columnSegment49T15872D9)

noncomputable def columnSegment49T14336D11 : AtomSource grid49 11 14336 :=
  (sourceJoin columnSegment49T14336D10 columnSegment49T15360D10)

noncomputable def columnSegment49T12288D12 : AtomSource grid49 12 12288 :=
  (sourceJoin columnSegment49T12288D11 columnSegment49T14336D11)

noncomputable def columnSegment49T8192D13 : AtomSource grid49 13 8192 :=
  (sourceJoin columnSegment49T8192D12 columnSegment49T12288D12)

noncomputable def columnSegment49T0D14 : AtomSource grid49 14 0 :=
  (sourceJoin columnSegment49T0D13 columnSegment49T8192D13)

noncomputable def columnSegment49T16384D9 : AtomSource grid49 9 16384 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published49T16384 published49T16400) (sourceJoin published49T16416 published49T16432)) (sourceJoin (sourceJoin published49T16448 published49T16464) (sourceJoin published49T16480 published49T16496))) (sourceJoin (sourceJoin (sourceJoin published49T16512 published49T16528) (sourceJoin published49T16544 published49T16560)) (sourceJoin (sourceJoin published49T16576 published49T16592) (sourceJoin published49T16608 published49T16624)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published49T16640 published49T16656) (sourceJoin published49T16672 published49T16688)) (sourceJoin (sourceJoin published49T16704 published49T16720) (sourceJoin published49T16736 published49T16752))) (sourceJoin (sourceJoin (sourceJoin published49T16768 published49T16784) (sourceJoin published49T16800 published49T16816)) (sourceJoin (sourceJoin published49T16832 published49T16848) (sourceJoin published49T16864 published49T16880)))))

noncomputable def columnSegment49T16896D9 : AtomSource grid49 9 16896 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published49T16896 published49T16912) (sourceJoin published49T16928 published49T16944)) (sourceJoin (sourceJoin published49T16960 published49T16976) (sourceJoin published49T16992 published49T17008))) (sourceJoin (sourceJoin (sourceJoin published49T17024 published49T17040) (sourceJoin published49T17056 published49T17072)) (sourceJoin (sourceJoin published49T17088 (sourceJoin published49T17104 published49T17112)) (sourceJoin (sourceJoin published49T17120 published49T17128) (sourceJoin published49T17136 published49T17144))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published49T17152 published49T17160) (sourceJoin published49T17168 published49T17176)) (sourceJoin (sourceJoin published49T17184 published49T17192) (sourceJoin published49T17200 published49T17208))) (sourceJoin (sourceJoin (sourceJoin published49T17216 published49T17224) (sourceJoin published49T17232 published49T17240)) (sourceJoin (sourceJoin published49T17248 published49T17256) (sourceJoin published49T17264 published49T17272)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published49T17280 published49T17288) (sourceJoin published49T17296 published49T17304)) (sourceJoin (sourceJoin published49T17312 published49T17320) (sourceJoin published49T17328 published49T17336))) (sourceJoin (sourceJoin (sourceJoin published49T17344 published49T17352) (sourceJoin published49T17360 (sourceJoin (sourceJoin published49T17368 (sourceEmpty grid49 (by decide))) (sourceEmpty grid49 (by decide))))) (sourceEmpty grid49 (by decide))))))

noncomputable def columnSegment49T16384D10 : AtomSource grid49 10 16384 :=
  (sourceJoin columnSegment49T16384D9 columnSegment49T16896D9)

noncomputable def columnSegment49T16384D11 : AtomSource grid49 11 16384 :=
  (sourceJoin columnSegment49T16384D10 (sourceEmpty grid49 (by decide)))

noncomputable def columnSegment49T16384D12 : AtomSource grid49 12 16384 :=
  (sourceJoin columnSegment49T16384D11 (sourceEmpty grid49 (by decide)))

noncomputable def columnSegment49T16384D13 : AtomSource grid49 13 16384 :=
  (sourceJoin columnSegment49T16384D12 (sourceEmpty grid49 (by decide)))

noncomputable def columnSegment49T16384D14 : AtomSource grid49 14 16384 :=
  (sourceJoin columnSegment49T16384D13 (sourceEmpty grid49 (by decide)))

noncomputable def columnSegment49T0D15 : AtomSource grid49 15 0 :=
  (sourceJoin columnSegment49T0D14 columnSegment49T16384D14)

noncomputable def publishedFirst49 : GridRow grid49 1 := initialFromSource grid49 columnSegment49T0D15 (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def outputPart5 : ℕ → ℤ
  | 0 => 0x3ef57cc36f3e04b293a73b56467ce53c4392fb9fa0925c99e24f4714adb71858da361d53fb762749565ff931540c6d1cad3eefaabe920b6964d781ac021895aa25d11c5eb07d5f322acccbd5268c41b38fac064eb0d9e37bace53f1aefd3679594c6d5eb3139de45185ede6e7d94b705748abb369197e332c1b84beb1a977e95b87b9fd1895458cddc70038870d7e06cde12d271bc68e5a1647a600dd630b82d0c5f40bd7b0296bbbbe6679dda763c0ffe5223066eb03899632c2f2e257d7ea2378b3aecd430e7207562f5a155a7c9bc8ac79ad294bba3c2eaa68fd4f8e1c0b1e9e69e4048f70d08fc4eb24ed22db592bb9a6818d1a9595ac1c232bd56e1dc7df00c5a69b40e35ab8251396096f9055741b8112a1dea1bfe0b96d39d645671c23027869dd6c0804faa08efd83e1581ecaa154990bc65111e4a47a372ff360175d65e1785d6917066f84acd64b8aacee18fbe192f4dc7e09d068af000d08cf4784874949230ffb110c13d51a5fcf9df6a508a9701bb8646ccd945a6ba69e203066d935694fba265680bea0b708f434610efe5abd31f72612c2157ae2d29c92b681aa14488bdeba63ec716bd70e6b8a460b6d4199ea81855df71a1f14c19c3524a4c96ab320dcfc2014a81bc96e8b9796c193c38bcbe7574116e933d192e60afe9dfcbccb4984dcfa2a69b9c4608cb898bba9a6a5d52402e263556f7aeca2b8aa986914cec1772a5a6c6ebf4b6220d5f63838f72a40c7a8e8e118ea56c8406fb47c798866a8b35904fea7902947333326dbf083617b46ab00d41d21dbf1602c522630e930ff531bde93d6ec6be5054dacb59fc8eba8bb18a8244069f4bd5718e97074121e74a2fe7318014a928c513f28784a2db562c427a780f9e6657b0211e9f75fd75e0a208a7acbdb28c932f8b40282e77a931f04cda09fa3a0b5dc60a6179947890e00569750acda071aaf14caf07efbb87f4a5783a1b97b87196dcdb713c4d088412b700e990449b3d0c8a63e0f3e571000f4e628199d38c1363dc743fd8a7863aeb3b3a341820c476c119b27106acdc2592c2e45a4899d5f2f17fffcc42f5bb0f3432f90522a538360068feff73171b001078535f220611b78c18c300284a1eb2144b9028900c673d44d024622a8a45c3892f6f6f7c8cd07e2eb42f8e1834b9e348a663a0ed4307c5f2cd1aa9f5cb766f704b6fe62a56e28b1ca2cd18a23b64ae5e897151cf71c0f3f43d2c9346b25b2bf45ce4b899d9a5b9a85d8b3d950164106d35f439613bdf9d212f2bdcff850
  | 1 => 0x39bbdd492da8d08a1bc3513c816558a4fffa681fec908e66ee21018d45f1e7ed9451bae643688b7968083f653aa909a734fb1a69b14a3ab2863dbd1ce54d92bac2cb91094ff6d5885bb82f2d6fd2a33c5449150a3ecdb686803e1efcaf42cf8068632a7e7beb98cbf76161078444d7287957617304611426242bc45efdcc1f2ab1cca0d7a7edc72e7646296a8f0dcf09c8b927e9bca6fca69a8cc408a9374860007bff2d4193eb07184134ca8cd787ca1d6e733688928b106d173b7ed2b9dedfaa2f98d62f6bc6b348f148d19a70a290bd9fcfa90ae86b63e2871e5a2c1f01b92b31209803407124aaea75770d17b5848f0c452406716ee8bf5083240e34ce1ef604be54c6943ffe039cb438e289ff86d962ddbde10c70a3eb27959b952fb2992b3c8bf94b0ea67fe4f3c369fe6332f69e037ff6e56087eede39eafb39455eafe24c57f18b707fa11f98b237a64da520a0ec256cf56c5d17681b0220234bf8ed034cf3526a577e2ebddbce2b2e453984b32fcad4e2a94af16b0193412873572898249fdb5108fe4b87f2f84417af95a71309145030667b2655006871fcbb8f63e5f90b08e1b5533d39c322f0b86a896536c28a8538bf2cf13509a9582d98e740fc7ee9feda39d32f9755b1e2690b8b5667713bc2f055701fcc7255a053dc1da1b7f85c092a831acd1e492847c72be662592774659da335f64d7cc29af1f2cadda57d312e6ad22a13db3a4241f0578897addc349f6ccfe2160afe541b6101faf401c1ee80bf51924c6f7660544c0c353653a44ea6e48dad3deed49d8a7103409ef46695c87c98f64c2c30528240b9a0910d44d21dcdf5b867198ff0c0e73ce502da070ae44bef513fff951aabf9a1a6fb3c9433cf8df738bed758d864a6e525ca4d192b8d6811ba63a0c945af1f706cc13360be7b58d7a7f6a108fef7488e49906b7bbbd180171be7208f4716b78ade2f317ae6c41f614028f2c21ef98193152f4593f41758177efb4d62ee499df0a506f4772b1d256c3e121e6f8c6437060f4dfa26c8c601c4eae4075e0e6d38758b1bbc138660c6d27c68fba16e1464423fa55a0512bca89bd93657cc60fd0b0a54137e6a27999396ec0424ae4b9ee031666ecb3d15a8dbe09e201601ed304f072df29fb1c3997fe202ede78621020ff51b2086e84e5c14cdf005cec85511399b3e90d198c3f96bbf36680829e78cfb208050e1ba9ac61eaf8315ebefc321ebb5a7923355862941529d3f34196f81103a06e3dcdef2b49b69329b2c1a1e4b973379bc9e2
  | _ => 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At128Certificate : PLift (DiscrepancyRange33 128 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At128 : DiscrepancyRange33 128 32 := rankRun33At128Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP.NodeMoments

def streamGridWord {R : ℕ+} {q k : ℕ} {g : Grid R q} (r : GridRow g k) (c j depth len : ℕ)
    (u : Bool) :=
  let b := k*g.base
  if b+delta u k ≤ j+1 then
    streamWideSamples 26 depth len (j+1-delta u k-b) (b+beta u k) (r.data c)
  else sampledGridWord r c j depth len u

def gridFromStream {R : ℕ+} {q k : ℕ} {g : Grid R q} (r : GridRow g k) (c j depth len : ℕ)
    (u : Bool) (z : {v : ℕ // v=streamGridWord r c j depth len u}) :
    {v : ℕ // v=sampledGridWord r c j depth len u} := by
  refine ⟨z.val,?_⟩
  rw [z.property]
  by_cases before : k*g.base+delta u k ≤ j+1
  · simp only [streamGridWord,sampledGridWord,ite_eq_left before,streamWideSamples_eq]
  · simp only [streamGridWord,ite_eq_right before]

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def assembleSegments49 {a : ℕ} (ha : a < 49)
    (part0 : {v : ℕ // v=columnSegment49T0D9.data a})
    (part1 : {v : ℕ // v=columnSegment49T512D9.data a})
    (part2 : {v : ℕ // v=columnSegment49T1024D9.data a})
    (part3 : {v : ℕ // v=columnSegment49T1536D9.data a})
    (part4 : {v : ℕ // v=columnSegment49T2048D9.data a})
    (part5 : {v : ℕ // v=columnSegment49T2560D9.data a})
    (part6 : {v : ℕ // v=columnSegment49T3072D9.data a})
    (part7 : {v : ℕ // v=columnSegment49T3584D9.data a})
    (part8 : {v : ℕ // v=columnSegment49T4096D9.data a})
    (part9 : {v : ℕ // v=columnSegment49T4608D9.data a})
    (part10 : {v : ℕ // v=columnSegment49T5120D9.data a})
    (part11 : {v : ℕ // v=columnSegment49T5632D9.data a})
    (part12 : {v : ℕ // v=columnSegment49T6144D9.data a})
    (part13 : {v : ℕ // v=columnSegment49T6656D9.data a})
    (part14 : {v : ℕ // v=columnSegment49T7168D9.data a})
    (part15 : {v : ℕ // v=columnSegment49T7680D9.data a})
    (part16 : {v : ℕ // v=columnSegment49T8192D9.data a})
    (part17 : {v : ℕ // v=columnSegment49T8704D9.data a})
    (part18 : {v : ℕ // v=columnSegment49T9216D9.data a})
    (part19 : {v : ℕ // v=columnSegment49T9728D9.data a})
    (part20 : {v : ℕ // v=columnSegment49T10240D9.data a})
    (part21 : {v : ℕ // v=columnSegment49T10752D9.data a})
    (part22 : {v : ℕ // v=columnSegment49T11264D9.data a})
    (part23 : {v : ℕ // v=columnSegment49T11776D9.data a})
    (part24 : {v : ℕ // v=columnSegment49T12288D9.data a})
    (part25 : {v : ℕ // v=columnSegment49T12800D9.data a})
    (part26 : {v : ℕ // v=columnSegment49T13312D9.data a})
    (part27 : {v : ℕ // v=columnSegment49T13824D9.data a})
    (part28 : {v : ℕ // v=columnSegment49T14336D9.data a})
    (part29 : {v : ℕ // v=columnSegment49T14848D9.data a})
    (part30 : {v : ℕ // v=columnSegment49T15360D9.data a})
    (part31 : {v : ℕ // v=columnSegment49T15872D9.data a})
    (part32 : {v : ℕ // v=columnSegment49T16384D9.data a})
    (part33 : {v : ℕ // v=columnSegment49T16896D9.data a}) : AtomColumn grid49 15 0 a :=
  (combineColumns (g:=grid49) (d:=14) (t:=0) (a:=a)
    (combineColumns (g:=grid49) (d:=13) (t:=0) (a:=a)
      (combineColumns (g:=grid49) (d:=12) (t:=0) (a:=a)
        (combineColumns (g:=grid49) (d:=11) (t:=0) (a:=a)
          (combineColumns (g:=grid49) (d:=10) (t:=0) (a:=a)
            (combineColumns (g:=grid49) (d:=9) (t:=0) (a:=a)
              (columnOfSource columnSegment49T0D9 ha part0)
              (columnOfSource columnSegment49T512D9 ha part1))
            (combineColumns (g:=grid49) (d:=9) (t:=1024) (a:=a)
              (columnOfSource columnSegment49T1024D9 ha part2)
              (columnOfSource columnSegment49T1536D9 ha part3)))
          (combineColumns (g:=grid49) (d:=10) (t:=2048) (a:=a)
            (combineColumns (g:=grid49) (d:=9) (t:=2048) (a:=a)
              (columnOfSource columnSegment49T2048D9 ha part4)
              (columnOfSource columnSegment49T2560D9 ha part5))
            (combineColumns (g:=grid49) (d:=9) (t:=3072) (a:=a)
              (columnOfSource columnSegment49T3072D9 ha part6)
              (columnOfSource columnSegment49T3584D9 ha part7))))
        (combineColumns (g:=grid49) (d:=11) (t:=4096) (a:=a)
          (combineColumns (g:=grid49) (d:=10) (t:=4096) (a:=a)
            (combineColumns (g:=grid49) (d:=9) (t:=4096) (a:=a)
              (columnOfSource columnSegment49T4096D9 ha part8)
              (columnOfSource columnSegment49T4608D9 ha part9))
            (combineColumns (g:=grid49) (d:=9) (t:=5120) (a:=a)
              (columnOfSource columnSegment49T5120D9 ha part10)
              (columnOfSource columnSegment49T5632D9 ha part11)))
          (combineColumns (g:=grid49) (d:=10) (t:=6144) (a:=a)
            (combineColumns (g:=grid49) (d:=9) (t:=6144) (a:=a)
              (columnOfSource columnSegment49T6144D9 ha part12)
              (columnOfSource columnSegment49T6656D9 ha part13))
            (combineColumns (g:=grid49) (d:=9) (t:=7168) (a:=a)
              (columnOfSource columnSegment49T7168D9 ha part14)
              (columnOfSource columnSegment49T7680D9 ha part15)))))
      (combineColumns (g:=grid49) (d:=12) (t:=8192) (a:=a)
        (combineColumns (g:=grid49) (d:=11) (t:=8192) (a:=a)
          (combineColumns (g:=grid49) (d:=10) (t:=8192) (a:=a)
            (combineColumns (g:=grid49) (d:=9) (t:=8192) (a:=a)
              (columnOfSource columnSegment49T8192D9 ha part16)
              (columnOfSource columnSegment49T8704D9 ha part17))
            (combineColumns (g:=grid49) (d:=9) (t:=9216) (a:=a)
              (columnOfSource columnSegment49T9216D9 ha part18)
              (columnOfSource columnSegment49T9728D9 ha part19)))
          (combineColumns (g:=grid49) (d:=10) (t:=10240) (a:=a)
            (combineColumns (g:=grid49) (d:=9) (t:=10240) (a:=a)
              (columnOfSource columnSegment49T10240D9 ha part20)
              (columnOfSource columnSegment49T10752D9 ha part21))
            (combineColumns (g:=grid49) (d:=9) (t:=11264) (a:=a)
              (columnOfSource columnSegment49T11264D9 ha part22)
              (columnOfSource columnSegment49T11776D9 ha part23))))
        (combineColumns (g:=grid49) (d:=11) (t:=12288) (a:=a)
          (combineColumns (g:=grid49) (d:=10) (t:=12288) (a:=a)
            (combineColumns (g:=grid49) (d:=9) (t:=12288) (a:=a)
              (columnOfSource columnSegment49T12288D9 ha part24)
              (columnOfSource columnSegment49T12800D9 ha part25))
            (combineColumns (g:=grid49) (d:=9) (t:=13312) (a:=a)
              (columnOfSource columnSegment49T13312D9 ha part26)
              (columnOfSource columnSegment49T13824D9 ha part27)))
          (combineColumns (g:=grid49) (d:=10) (t:=14336) (a:=a)
            (combineColumns (g:=grid49) (d:=9) (t:=14336) (a:=a)
              (columnOfSource columnSegment49T14336D9 ha part28)
              (columnOfSource columnSegment49T14848D9 ha part29))
            (combineColumns (g:=grid49) (d:=9) (t:=15360) (a:=a)
              (columnOfSource columnSegment49T15360D9 ha part30)
              (columnOfSource columnSegment49T15872D9 ha part31))))))
    (combineColumns (g:=grid49) (d:=13) (t:=16384) (a:=a)
      (combineColumns (g:=grid49) (d:=12) (t:=16384) (a:=a)
        (combineColumns (g:=grid49) (d:=11) (t:=16384) (a:=a)
          (combineColumns (g:=grid49) (d:=10) (t:=16384) (a:=a)
            (combineColumns (g:=grid49) (d:=9) (t:=16384) (a:=a)
              (columnOfSource columnSegment49T16384D9 ha part32)
              (columnOfSource columnSegment49T16896D9 ha part33))
            (emptyColumn (d:=10) (t:=17408) (a:=a) grid49 ha (by decide)))
          (emptyColumn (d:=11) (t:=18432) (a:=a) grid49 ha (by decide)))
        (emptyColumn (d:=12) (t:=20480) (a:=a) grid49 ha (by decide)))
      (emptyColumn (d:=13) (t:=24576) (a:=a) grid49 ha (by decide))))

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def input (i : ℕ) : ℤ :=
  match i / 8 with
  | 0 => inputPart0 (i % 8)
  | 1 => inputPart1 (i % 8)
  | 2 => inputPart2 (i % 8)
  | 3 => inputPart3 (i % 8)
  | 4 => inputPart4 (i % 8)
  | 5 => inputPart5 (i % 8)
  | 6 => inputPart6 (i % 8)
  | 7 => inputPart7 (i % 8)
  | 8 => inputPart8 (i % 8)
  | 9 => inputPart9 (i % 8)
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def output (i : ℕ) : ℤ :=
  match i / 8 with
  | 0 => outputPart0 (i % 8)
  | 1 => outputPart1 (i % 8)
  | 2 => outputPart2 (i % 8)
  | 3 => outputPart3 (i % 8)
  | 4 => outputPart4 (i % 8)
  | 5 => outputPart5 (i % 8)
  | _ => 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

def streamedValues {R : ℕ+} {q : ℕ} {g : Grid R q} (l : BandLayout R) (family : GridFamily g)
    (c : ℕ) (p : Fin 4) (s : Fin 3) (m : Fin 7) (v : Bool) :=
  streamGridWord (family.rows m) c (l.firstBin p s) (wordDepth l p s) (l.length p s) v

theorem streamWindowWord {R : ℕ+} {q c φ e : ℕ} {g : Grid R q} {l : BandLayout R}
    {slope budget : ℕ → ℕ} {off : Bool → ℕ → ℤ} (room : LayoutRoom g l) (family : GridFamily g)
    (hc : c < g.group.count) (p : Fin 4) (s : Fin 3) (u : Bool)
    (target : {v : ℕ // v=phaseCover l 104 φ e slope budget off p s u})
    (ok : signedWordCheck u 104 (l.length p s+1) target.val
      (sideWord (streamedValues l family c p s) u false) (sideWord (streamedValues l family c p s) u true)=true) :
    FastGridCheck (buildLayoutBatch room family hc) φ e slope budget off p s u := by
  apply signsOfGridFamily room family hc p s u target (streamedValues l family c p s) _ ok
  intro m v
  exact (gridFromStream (family.rows m) c (l.firstBin p s) (wordDepth l p s) (l.length p s) v ⟨_,rfl⟩).property

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C10Details
end SourcePackedColumn49C10Details
open SourcePackedColumn49C10Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part0 := savedNatural (columnSegment49T0D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part1 := savedNatural (columnSegment49T512D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part2 := savedNatural (columnSegment49T1024D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part3 := savedNatural (columnSegment49T1536D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part4 := savedNatural (columnSegment49T2048D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part5 := savedNatural (columnSegment49T2560D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part6 := savedNatural (columnSegment49T3072D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part7 := savedNatural (columnSegment49T3584D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part8 := savedNatural (columnSegment49T4096D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part9 := savedNatural (columnSegment49T4608D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part10 := savedNatural (columnSegment49T5120D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part11 := savedNatural (columnSegment49T5632D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part12 := savedNatural (columnSegment49T6144D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part13 := savedNatural (columnSegment49T6656D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part14 := savedNatural (columnSegment49T7168D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part15 := savedNatural (columnSegment49T7680D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part16 := savedNatural (columnSegment49T8192D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part17 := savedNatural (columnSegment49T8704D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part18 := savedNatural (columnSegment49T9216D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part19 := savedNatural (columnSegment49T9728D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part20 := savedNatural (columnSegment49T10240D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part21 := savedNatural (columnSegment49T10752D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part22 := savedNatural (columnSegment49T11264D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part23 := savedNatural (columnSegment49T11776D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part24 := savedNatural (columnSegment49T12288D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part25 := savedNatural (columnSegment49T12800D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part26 := savedNatural (columnSegment49T13312D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part27 := savedNatural (columnSegment49T13824D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part28 := savedNatural (columnSegment49T14336D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part29 := savedNatural (columnSegment49T14848D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part30 := savedNatural (columnSegment49T15360D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part31 := savedNatural (columnSegment49T15872D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part32 := savedNatural (columnSegment49T16384D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.part33 := savedNatural (columnSegment49T16896D9.data 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.assembled : AtomColumn grid49 15 0 12 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C10Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A12 : AtomColumn grid49 15 0 12 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C18Details
end SourcePackedColumn49C18Details
open SourcePackedColumn49C18Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part0 := savedNatural (columnSegment49T0D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part1 := savedNatural (columnSegment49T512D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part2 := savedNatural (columnSegment49T1024D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part3 := savedNatural (columnSegment49T1536D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part4 := savedNatural (columnSegment49T2048D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part5 := savedNatural (columnSegment49T2560D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part6 := savedNatural (columnSegment49T3072D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part7 := savedNatural (columnSegment49T3584D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part8 := savedNatural (columnSegment49T4096D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part9 := savedNatural (columnSegment49T4608D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part10 := savedNatural (columnSegment49T5120D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part11 := savedNatural (columnSegment49T5632D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part12 := savedNatural (columnSegment49T6144D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part13 := savedNatural (columnSegment49T6656D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part14 := savedNatural (columnSegment49T7168D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part15 := savedNatural (columnSegment49T7680D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part16 := savedNatural (columnSegment49T8192D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part17 := savedNatural (columnSegment49T8704D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part18 := savedNatural (columnSegment49T9216D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part19 := savedNatural (columnSegment49T9728D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part20 := savedNatural (columnSegment49T10240D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part21 := savedNatural (columnSegment49T10752D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part22 := savedNatural (columnSegment49T11264D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part23 := savedNatural (columnSegment49T11776D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part24 := savedNatural (columnSegment49T12288D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part25 := savedNatural (columnSegment49T12800D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part26 := savedNatural (columnSegment49T13312D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part27 := savedNatural (columnSegment49T13824D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part28 := savedNatural (columnSegment49T14336D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part29 := savedNatural (columnSegment49T14848D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part30 := savedNatural (columnSegment49T15360D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part31 := savedNatural (columnSegment49T15872D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part32 := savedNatural (columnSegment49T16384D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.part33 := savedNatural (columnSegment49T16896D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.assembled : AtomColumn grid49 15 0 22 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C18Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A22 : AtomColumn grid49 15 0 22 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C20Details
end SourcePackedColumn49C20Details
open SourcePackedColumn49C20Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part0 := savedNatural (columnSegment49T0D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part1 := savedNatural (columnSegment49T512D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part2 := savedNatural (columnSegment49T1024D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part3 := savedNatural (columnSegment49T1536D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part4 := savedNatural (columnSegment49T2048D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part5 := savedNatural (columnSegment49T2560D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part6 := savedNatural (columnSegment49T3072D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part7 := savedNatural (columnSegment49T3584D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part8 := savedNatural (columnSegment49T4096D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part9 := savedNatural (columnSegment49T4608D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part10 := savedNatural (columnSegment49T5120D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part11 := savedNatural (columnSegment49T5632D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part12 := savedNatural (columnSegment49T6144D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part13 := savedNatural (columnSegment49T6656D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part14 := savedNatural (columnSegment49T7168D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part15 := savedNatural (columnSegment49T7680D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part16 := savedNatural (columnSegment49T8192D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part17 := savedNatural (columnSegment49T8704D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part18 := savedNatural (columnSegment49T9216D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part19 := savedNatural (columnSegment49T9728D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part20 := savedNatural (columnSegment49T10240D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part21 := savedNatural (columnSegment49T10752D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part22 := savedNatural (columnSegment49T11264D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part23 := savedNatural (columnSegment49T11776D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part24 := savedNatural (columnSegment49T12288D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part25 := savedNatural (columnSegment49T12800D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part26 := savedNatural (columnSegment49T13312D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part27 := savedNatural (columnSegment49T13824D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part28 := savedNatural (columnSegment49T14336D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part29 := savedNatural (columnSegment49T14848D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part30 := savedNatural (columnSegment49T15360D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part31 := savedNatural (columnSegment49T15872D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part32 := savedNatural (columnSegment49T16384D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.part33 := savedNatural (columnSegment49T16896D9.data 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.assembled : AtomColumn grid49 15 0 24 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C20Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A24 : AtomColumn grid49 15 0 24 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C23Details
end SourcePackedColumn49C23Details
open SourcePackedColumn49C23Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part0 := savedNatural (columnSegment49T0D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part1 := savedNatural (columnSegment49T512D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part2 := savedNatural (columnSegment49T1024D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part3 := savedNatural (columnSegment49T1536D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part4 := savedNatural (columnSegment49T2048D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part5 := savedNatural (columnSegment49T2560D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part6 := savedNatural (columnSegment49T3072D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part7 := savedNatural (columnSegment49T3584D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part8 := savedNatural (columnSegment49T4096D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part9 := savedNatural (columnSegment49T4608D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part10 := savedNatural (columnSegment49T5120D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part11 := savedNatural (columnSegment49T5632D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part12 := savedNatural (columnSegment49T6144D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part13 := savedNatural (columnSegment49T6656D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part14 := savedNatural (columnSegment49T7168D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part15 := savedNatural (columnSegment49T7680D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part16 := savedNatural (columnSegment49T8192D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part17 := savedNatural (columnSegment49T8704D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part18 := savedNatural (columnSegment49T9216D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part19 := savedNatural (columnSegment49T9728D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part20 := savedNatural (columnSegment49T10240D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part21 := savedNatural (columnSegment49T10752D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part22 := savedNatural (columnSegment49T11264D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part23 := savedNatural (columnSegment49T11776D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part24 := savedNatural (columnSegment49T12288D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part25 := savedNatural (columnSegment49T12800D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part26 := savedNatural (columnSegment49T13312D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part27 := savedNatural (columnSegment49T13824D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part28 := savedNatural (columnSegment49T14336D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part29 := savedNatural (columnSegment49T14848D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part30 := savedNatural (columnSegment49T15360D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part31 := savedNatural (columnSegment49T15872D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part32 := savedNatural (columnSegment49T16384D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.part33 := savedNatural (columnSegment49T16896D9.data 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.assembled : AtomColumn grid49 15 0 27 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C23Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A27 : AtomColumn grid49 15 0 27 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C25Details
end SourcePackedColumn49C25Details
open SourcePackedColumn49C25Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part0 := savedNatural (columnSegment49T0D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part1 := savedNatural (columnSegment49T512D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part2 := savedNatural (columnSegment49T1024D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part3 := savedNatural (columnSegment49T1536D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part4 := savedNatural (columnSegment49T2048D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part5 := savedNatural (columnSegment49T2560D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part6 := savedNatural (columnSegment49T3072D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part7 := savedNatural (columnSegment49T3584D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part8 := savedNatural (columnSegment49T4096D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part9 := savedNatural (columnSegment49T4608D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part10 := savedNatural (columnSegment49T5120D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part11 := savedNatural (columnSegment49T5632D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part12 := savedNatural (columnSegment49T6144D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part13 := savedNatural (columnSegment49T6656D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part14 := savedNatural (columnSegment49T7168D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part15 := savedNatural (columnSegment49T7680D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part16 := savedNatural (columnSegment49T8192D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part17 := savedNatural (columnSegment49T8704D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part18 := savedNatural (columnSegment49T9216D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part19 := savedNatural (columnSegment49T9728D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part20 := savedNatural (columnSegment49T10240D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part21 := savedNatural (columnSegment49T10752D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part22 := savedNatural (columnSegment49T11264D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part23 := savedNatural (columnSegment49T11776D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part24 := savedNatural (columnSegment49T12288D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part25 := savedNatural (columnSegment49T12800D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part26 := savedNatural (columnSegment49T13312D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part27 := savedNatural (columnSegment49T13824D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part28 := savedNatural (columnSegment49T14336D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part29 := savedNatural (columnSegment49T14848D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part30 := savedNatural (columnSegment49T15360D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part31 := savedNatural (columnSegment49T15872D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part32 := savedNatural (columnSegment49T16384D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.part33 := savedNatural (columnSegment49T16896D9.data 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.assembled : AtomColumn grid49 15 0 30 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C25Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A30 : AtomColumn grid49 15 0 30 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C28Details
end SourcePackedColumn49C28Details
open SourcePackedColumn49C28Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part0 := savedNatural (columnSegment49T0D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part1 := savedNatural (columnSegment49T512D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part2 := savedNatural (columnSegment49T1024D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part3 := savedNatural (columnSegment49T1536D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part4 := savedNatural (columnSegment49T2048D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part5 := savedNatural (columnSegment49T2560D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part6 := savedNatural (columnSegment49T3072D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part7 := savedNatural (columnSegment49T3584D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part8 := savedNatural (columnSegment49T4096D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part9 := savedNatural (columnSegment49T4608D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part10 := savedNatural (columnSegment49T5120D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part11 := savedNatural (columnSegment49T5632D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part12 := savedNatural (columnSegment49T6144D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part13 := savedNatural (columnSegment49T6656D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part14 := savedNatural (columnSegment49T7168D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part15 := savedNatural (columnSegment49T7680D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part16 := savedNatural (columnSegment49T8192D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part17 := savedNatural (columnSegment49T8704D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part18 := savedNatural (columnSegment49T9216D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part19 := savedNatural (columnSegment49T9728D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part20 := savedNatural (columnSegment49T10240D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part21 := savedNatural (columnSegment49T10752D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part22 := savedNatural (columnSegment49T11264D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part23 := savedNatural (columnSegment49T11776D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part24 := savedNatural (columnSegment49T12288D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part25 := savedNatural (columnSegment49T12800D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part26 := savedNatural (columnSegment49T13312D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part27 := savedNatural (columnSegment49T13824D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part28 := savedNatural (columnSegment49T14336D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part29 := savedNatural (columnSegment49T14848D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part30 := savedNatural (columnSegment49T15360D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part31 := savedNatural (columnSegment49T15872D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part32 := savedNatural (columnSegment49T16384D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.part33 := savedNatural (columnSegment49T16896D9.data 33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.assembled : AtomColumn grid49 15 0 33 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C28Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A33 : AtomColumn grid49 15 0 33 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C34Details
end SourcePackedColumn49C34Details
open SourcePackedColumn49C34Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part0 := savedNatural (columnSegment49T0D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part1 := savedNatural (columnSegment49T512D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part2 := savedNatural (columnSegment49T1024D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part3 := savedNatural (columnSegment49T1536D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part4 := savedNatural (columnSegment49T2048D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part5 := savedNatural (columnSegment49T2560D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part6 := savedNatural (columnSegment49T3072D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part7 := savedNatural (columnSegment49T3584D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part8 := savedNatural (columnSegment49T4096D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part9 := savedNatural (columnSegment49T4608D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part10 := savedNatural (columnSegment49T5120D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part11 := savedNatural (columnSegment49T5632D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part12 := savedNatural (columnSegment49T6144D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part13 := savedNatural (columnSegment49T6656D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part14 := savedNatural (columnSegment49T7168D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part15 := savedNatural (columnSegment49T7680D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part16 := savedNatural (columnSegment49T8192D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part17 := savedNatural (columnSegment49T8704D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part18 := savedNatural (columnSegment49T9216D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part19 := savedNatural (columnSegment49T9728D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part20 := savedNatural (columnSegment49T10240D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part21 := savedNatural (columnSegment49T10752D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part22 := savedNatural (columnSegment49T11264D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part23 := savedNatural (columnSegment49T11776D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part24 := savedNatural (columnSegment49T12288D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part25 := savedNatural (columnSegment49T12800D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part26 := savedNatural (columnSegment49T13312D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part27 := savedNatural (columnSegment49T13824D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part28 := savedNatural (columnSegment49T14336D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part29 := savedNatural (columnSegment49T14848D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part30 := savedNatural (columnSegment49T15360D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part31 := savedNatural (columnSegment49T15872D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part32 := savedNatural (columnSegment49T16384D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.part33 := savedNatural (columnSegment49T16896D9.data 40)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.assembled : AtomColumn grid49 15 0 40 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C34Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A40 : AtomColumn grid49 15 0 40 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C35Details
end SourcePackedColumn49C35Details
open SourcePackedColumn49C35Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part0 := savedNatural (columnSegment49T0D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part1 := savedNatural (columnSegment49T512D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part2 := savedNatural (columnSegment49T1024D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part3 := savedNatural (columnSegment49T1536D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part4 := savedNatural (columnSegment49T2048D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part5 := savedNatural (columnSegment49T2560D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part6 := savedNatural (columnSegment49T3072D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part7 := savedNatural (columnSegment49T3584D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part8 := savedNatural (columnSegment49T4096D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part9 := savedNatural (columnSegment49T4608D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part10 := savedNatural (columnSegment49T5120D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part11 := savedNatural (columnSegment49T5632D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part12 := savedNatural (columnSegment49T6144D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part13 := savedNatural (columnSegment49T6656D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part14 := savedNatural (columnSegment49T7168D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part15 := savedNatural (columnSegment49T7680D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part16 := savedNatural (columnSegment49T8192D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part17 := savedNatural (columnSegment49T8704D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part18 := savedNatural (columnSegment49T9216D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part19 := savedNatural (columnSegment49T9728D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part20 := savedNatural (columnSegment49T10240D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part21 := savedNatural (columnSegment49T10752D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part22 := savedNatural (columnSegment49T11264D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part23 := savedNatural (columnSegment49T11776D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part24 := savedNatural (columnSegment49T12288D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part25 := savedNatural (columnSegment49T12800D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part26 := savedNatural (columnSegment49T13312D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part27 := savedNatural (columnSegment49T13824D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part28 := savedNatural (columnSegment49T14336D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part29 := savedNatural (columnSegment49T14848D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part30 := savedNatural (columnSegment49T15360D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part31 := savedNatural (columnSegment49T15872D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part32 := savedNatural (columnSegment49T16384D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.part33 := savedNatural (columnSegment49T16896D9.data 41)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.assembled : AtomColumn grid49 15 0 41 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C35Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A41 : AtomColumn grid49 15 0 41 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C36Details
end SourcePackedColumn49C36Details
open SourcePackedColumn49C36Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part0 := savedNatural (columnSegment49T0D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part1 := savedNatural (columnSegment49T512D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part2 := savedNatural (columnSegment49T1024D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part3 := savedNatural (columnSegment49T1536D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part4 := savedNatural (columnSegment49T2048D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part5 := savedNatural (columnSegment49T2560D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part6 := savedNatural (columnSegment49T3072D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part7 := savedNatural (columnSegment49T3584D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part8 := savedNatural (columnSegment49T4096D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part9 := savedNatural (columnSegment49T4608D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part10 := savedNatural (columnSegment49T5120D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part11 := savedNatural (columnSegment49T5632D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part12 := savedNatural (columnSegment49T6144D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part13 := savedNatural (columnSegment49T6656D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part14 := savedNatural (columnSegment49T7168D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part15 := savedNatural (columnSegment49T7680D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part16 := savedNatural (columnSegment49T8192D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part17 := savedNatural (columnSegment49T8704D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part18 := savedNatural (columnSegment49T9216D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part19 := savedNatural (columnSegment49T9728D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part20 := savedNatural (columnSegment49T10240D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part21 := savedNatural (columnSegment49T10752D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part22 := savedNatural (columnSegment49T11264D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part23 := savedNatural (columnSegment49T11776D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part24 := savedNatural (columnSegment49T12288D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part25 := savedNatural (columnSegment49T12800D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part26 := savedNatural (columnSegment49T13312D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part27 := savedNatural (columnSegment49T13824D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part28 := savedNatural (columnSegment49T14336D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part29 := savedNatural (columnSegment49T14848D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part30 := savedNatural (columnSegment49T15360D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part31 := savedNatural (columnSegment49T15872D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part32 := savedNatural (columnSegment49T16384D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.part33 := savedNatural (columnSegment49T16896D9.data 43)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.assembled : AtomColumn grid49 15 0 43 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C36Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A43 : AtomColumn grid49 15 0 43 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C5Details
end SourcePackedColumn49C5Details
open SourcePackedColumn49C5Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part0 := savedNatural (columnSegment49T0D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part1 := savedNatural (columnSegment49T512D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part2 := savedNatural (columnSegment49T1024D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part3 := savedNatural (columnSegment49T1536D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part4 := savedNatural (columnSegment49T2048D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part5 := savedNatural (columnSegment49T2560D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part6 := savedNatural (columnSegment49T3072D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part7 := savedNatural (columnSegment49T3584D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part8 := savedNatural (columnSegment49T4096D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part9 := savedNatural (columnSegment49T4608D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part10 := savedNatural (columnSegment49T5120D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part11 := savedNatural (columnSegment49T5632D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part12 := savedNatural (columnSegment49T6144D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part13 := savedNatural (columnSegment49T6656D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part14 := savedNatural (columnSegment49T7168D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part15 := savedNatural (columnSegment49T7680D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part16 := savedNatural (columnSegment49T8192D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part17 := savedNatural (columnSegment49T8704D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part18 := savedNatural (columnSegment49T9216D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part19 := savedNatural (columnSegment49T9728D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part20 := savedNatural (columnSegment49T10240D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part21 := savedNatural (columnSegment49T10752D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part22 := savedNatural (columnSegment49T11264D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part23 := savedNatural (columnSegment49T11776D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part24 := savedNatural (columnSegment49T12288D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part25 := savedNatural (columnSegment49T12800D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part26 := savedNatural (columnSegment49T13312D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part27 := savedNatural (columnSegment49T13824D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part28 := savedNatural (columnSegment49T14336D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part29 := savedNatural (columnSegment49T14848D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part30 := savedNatural (columnSegment49T15360D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part31 := savedNatural (columnSegment49T15872D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part32 := savedNatural (columnSegment49T16384D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.part33 := savedNatural (columnSegment49T16896D9.data 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.assembled : AtomColumn grid49 15 0 6 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C5Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A6 : AtomColumn grid49 15 0 6 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C7Details
end SourcePackedColumn49C7Details
open SourcePackedColumn49C7Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part0 := savedNatural (columnSegment49T0D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part1 := savedNatural (columnSegment49T512D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part2 := savedNatural (columnSegment49T1024D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part3 := savedNatural (columnSegment49T1536D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part4 := savedNatural (columnSegment49T2048D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part5 := savedNatural (columnSegment49T2560D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part6 := savedNatural (columnSegment49T3072D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part7 := savedNatural (columnSegment49T3584D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part8 := savedNatural (columnSegment49T4096D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part9 := savedNatural (columnSegment49T4608D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part10 := savedNatural (columnSegment49T5120D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part11 := savedNatural (columnSegment49T5632D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part12 := savedNatural (columnSegment49T6144D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part13 := savedNatural (columnSegment49T6656D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part14 := savedNatural (columnSegment49T7168D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part15 := savedNatural (columnSegment49T7680D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part16 := savedNatural (columnSegment49T8192D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part17 := savedNatural (columnSegment49T8704D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part18 := savedNatural (columnSegment49T9216D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part19 := savedNatural (columnSegment49T9728D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part20 := savedNatural (columnSegment49T10240D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part21 := savedNatural (columnSegment49T10752D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part22 := savedNatural (columnSegment49T11264D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part23 := savedNatural (columnSegment49T11776D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part24 := savedNatural (columnSegment49T12288D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part25 := savedNatural (columnSegment49T12800D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part26 := savedNatural (columnSegment49T13312D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part27 := savedNatural (columnSegment49T13824D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part28 := savedNatural (columnSegment49T14336D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part29 := savedNatural (columnSegment49T14848D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part30 := savedNatural (columnSegment49T15360D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part31 := savedNatural (columnSegment49T15872D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part32 := savedNatural (columnSegment49T16384D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.part33 := savedNatural (columnSegment49T16896D9.data 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.assembled : AtomColumn grid49 15 0 9 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C7Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A9 : AtomColumn grid49 15 0 9 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn49C8Details
end SourcePackedColumn49C8Details
open SourcePackedColumn49C8Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part0 := savedNatural (columnSegment49T0D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part1 := savedNatural (columnSegment49T512D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part2 := savedNatural (columnSegment49T1024D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part3 := savedNatural (columnSegment49T1536D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part4 := savedNatural (columnSegment49T2048D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part5 := savedNatural (columnSegment49T2560D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part6 := savedNatural (columnSegment49T3072D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part7 := savedNatural (columnSegment49T3584D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part8 := savedNatural (columnSegment49T4096D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part9 := savedNatural (columnSegment49T4608D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part10 := savedNatural (columnSegment49T5120D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part11 := savedNatural (columnSegment49T5632D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part12 := savedNatural (columnSegment49T6144D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part13 := savedNatural (columnSegment49T6656D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part14 := savedNatural (columnSegment49T7168D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part15 := savedNatural (columnSegment49T7680D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part16 := savedNatural (columnSegment49T8192D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part17 := savedNatural (columnSegment49T8704D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part18 := savedNatural (columnSegment49T9216D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part19 := savedNatural (columnSegment49T9728D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part20 := savedNatural (columnSegment49T10240D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part21 := savedNatural (columnSegment49T10752D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part22 := savedNatural (columnSegment49T11264D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part23 := savedNatural (columnSegment49T11776D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part24 := savedNatural (columnSegment49T12288D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part25 := savedNatural (columnSegment49T12800D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part26 := savedNatural (columnSegment49T13312D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part27 := savedNatural (columnSegment49T13824D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part28 := savedNatural (columnSegment49T14336D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part29 := savedNatural (columnSegment49T14848D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part30 := savedNatural (columnSegment49T15360D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part31 := savedNatural (columnSegment49T15872D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part32 := savedNatural (columnSegment49T16384D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.part33 := savedNatural (columnSegment49T16896D9.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.assembled : AtomColumn grid49 15 0 10 :=
  assembleSegments49 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn49C8Details.numeral := savedNatural assembled.data

noncomputable def compactColumn49A10 : AtomColumn grid49 15 0 10 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate20Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 20 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 20 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate20 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 20 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 20 i.val) [ZMOD product] := certificate20Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate21Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 21 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 21 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate21 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 21 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 21 i.val) [ZMOD product] := certificate21Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate22Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 22 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 22 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate22 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 22 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 22 i.val) [ZMOD product] := certificate22Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate23Certificate : PLift (∀ i : Fin 42,
    (∑ k ∈ range 76, recover 23 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 23 i.val) [ZMOD product]) :=
  ⟨by decide +kernel⟩

theorem certificate23 : ∀ i : Fin 42,
    (∑ k ∈ range 76, recover 23 k * evaluate k i.val * input k) ≡
    output (residueMap49.difference 23 i.val) [ZMOD product] := certificate23Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic49.Packed
end

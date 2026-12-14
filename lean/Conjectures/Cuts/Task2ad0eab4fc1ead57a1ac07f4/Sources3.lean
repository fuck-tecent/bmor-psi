import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources102
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources108
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources124
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources17
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources19

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket45

namespace SourceBucketTable45Details
end SourceBucketTable45Details
open SourceBucketTable45Details

private def SourceBucketTable45Details.counts (a : ℕ) := lane 32 a 0x5c3f8d005c3f8000000000005c3f780000000000000000005c3f78005c3f8a0000000000000000005c3f7300000000005c3f73005c3f7b00000000005c3f6b005c3f7a00000000005c3f730000000000000000005c3f8b005c3f720000000000000000005c3f8300000000005c3f8b005c3f8b00000000005c3f8d005c3f8f00000000005c3f940000000000000000005c3f7b005c3f860000000000000000005c3f8f00000000005c3f86005c3f7800000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0xa605b4c00000a66b70670000a6d1c9bd0000a738f84f0000a7a0c91a0000a8093e1d0000a87221be0000a8dc8fd50000a947aa8c0000a9b374170000aa1fb36d0000aa8ce1660000aafb3f810000ab6a95ba0000abda69a60000ac4cc3110000acbfa1190000ad32c1e20000ada669170000ae1bf09b0000ae9204390000af085e620000af7f469f0000aff82ace0000b072844e0000b0ed298d0000b16867660000b1e3f21a0000b26102c70000b2de629a0000b35da5ae0000b3de86b80000b461bd4f0000b4e5a29e0000b56aeae30000b5f0e7720000b677f60b0000b70078ea0000b789b8f10000b81418930000b89f9c900000b92cadf30000b9bbbcb00000ba4c6d610000badf361d0000bb73b6fc0000bc0988ca0000bca03e8c0000bd39b0bb0000bdd39a220000be6eed910000bf0bb1c10000bfa96f980000c047ab6e0000c0e8693b0000c18c44c40000c230a8460000c2d61e630000c37d37320000c425fb100000c4cf4f2f0000c57a59e70000c627242f0000c6d6ed170000c7888edd0000c83ad0790000c8eef8680000c9a511250000ca5e7e1c0000cb19f9890000cbdbe8cf0000cc9e96aa0000cd65db7b0000ce2f80cd0000cefac3eb0000cfc956dc0000d0999c280000d16d5bee0000d2468c9f0000d3219dab0000d3fda2040000d4db935a0000d5bd79070000d6a26df20000d78978ed0000d873b77e0000d95f0c540000da4ff8280000db420a610000dc3a07c50000dd36f7b30000de36740a0000df3b31750000e044048f0000e14fa32d0000e25f8fd70000e373ee960000e48e75f30000e5adcaad0000e6d06a750000e7f4b70e0000e921b0160000ea541dc70000eb9413f20000ecd820e40000ee1e43520000ef68a5930000f0c2d11c0000f22938130000f3922c130000f500566e0000f6769c2b0000f7efaa470000f97152820000fafbfbac0000fc9013f90000fe34f0bc0000ffdd531800010190a31c0001034b8dad0001050a5f3f000106d13492000108b1e7ed00010aaf97f100010cb274a200010ebffd06000110d3062d00011303661b0001153a08e60001178452a2000119e3accf00011c51ee8000011ed7f80100012177ad1d00012420665f000126fa18b4000129de721200012ce4b42d00013003591f00013384f08400013727785400013adb64c600013eb4213d000142a05da2000146b6037100014b29a6e600014fefac89000154f3920d00015a60fe2800015ff58dc2000165df66e300016c5e27360001731544d600017a8f0060000182fd0a5400018c33d3b7000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x4005931008ac40058977a79d40057fdfd30f40057648bd7b40056cb238ec4005631c45f340055986b36140054ff27b0b4005465ed8b840053ccbcb4f40053339248b400529a745424005201667b440051686599840050cf6b2c24005036918724004f9dbe8a74004f04eeebc4004e6c25f354004dd374d894004d3acaac14004ca223eb34004c0983f324004b70fc6494004ad886ab04004a401487340049a7a9a1b400490f424784004876ecd9040047de9b2ca40047465f71c40046ae364a6400461627be2400457e20ed140044e629736400444e39dbc40043b655e82400431e81e974004286b5cef40041eef5d3f400415741e3540040bf9e47b40040280f35f4003f9090eac4003ef927ff24003e61d01584003dca8555a4003d33432db4003c9c1ba324003c04f88914003b6de32564003ad6db53f4003a3fdca9b40039a8e298a4003911ff959400387b38e0f40037e476eaa400374dbeaac40036b714e1e400362079ece4003589e3d1840034f35c7dc400345ce448840033c6856fa400333035ecb4003299eb8f24003203b0f67400316d8639040030d7761714003041762d74002faba83554002f15dfe854002e803a2a14002deaa5bed4002d551d4b74002cbfac8724002c2a480304002b94fbb834002affd51764002a6abb1d240029d5a79fc4002940a0d1e40028abb42c74002816db60b40027820fcac40026ed5893d4002658a82b740025c41aa55400252f9410e400249b312bd4002406eb4364002372b453f40022de9b379400224a9936540021b6a6b414002122cbc11400208f08a974001ffb6630b4001f67dc9854001ed463b264001e40f34804001dadae0844001d1a837294001c879886b4001bf4c062d4001b61f19fa4001acf362454001a3cbf7e540019aa7c1af40019184348140018861f72040017f41bdf740017622361b40016d04c2f2400163e96ed540015ad04863400151bae4b8400148a645d840013f93fcf2400136834eec40012d736ea04001246532c840011b5c10e4400112585695400109558ba140010054a4664000f754b4b04000ee59b7494000e55fc29b4000dc68f2754000d37561ad4000ca840f234000c196317b4000b8abee8a4000afc2e5df4000a6e0444b40009dfefacb40009521d12940008c47852240008377fff940007aabcd2b400071e14eda4000691a54d340006055289440005793b87d40004eda36a240004627273740003d78a687400034d16e6740002c2cc7854000238d782440001af6d139400012633c4b400009d98e614000015af4cd3ffff8e48f9a400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x40059310215240058977be0040057fdfeb2b40057648d81540056cb255c74005631c652f40055986d66140054ff29f3a4005465efabf40053ccbedfc40053339446b400529a768404005201688fa4005168677bf40050cf6cea74005036936eb4004f9dc09eb4004f04f11b84004e6c286984004dd37761a4004d3acd1d24004ca22639e4004c098665e4004b70ff0914004ad8893404004a4016fd640049a7abd18400490f4445a4004876eef2940047de9d2ac40047466198f40046ae38b7c40046162a3e6400457e2355540044e62be5e400444e3c27940043b6584bf400431e841e64004286b7e8940041eef7aba4004157439c540040bf9fe704004028110514003f9092d6d4003ef929c094003e61d1fab4003dca8713b4003d334512e4003c9c1da024003c04fab094003b6de51684003ad6dd29d4003a3fde47840039a8e406d4003912011d4400387b3a98240037e478d9d400374dc0b5140036b71722740036207c0304003589e5d7a40034f35e9fc400345ce643840033c687471400333037dbd4003299eda884003203b2f07400316d8816440030d777e874003041782094002fabaa57b4002f15e22ab4002e803c4e24002deaa81274002d551f7644002cbfaed244002c2a4a2424002b94fe10c4002affd748e4002a6abd2a340029d5a97704002940a2c0a40028abb5f4a4002816dd12f400278211c1c40026ed5ab2f4002658aa6c140025c41ca17400252f95fa8400249b32ea14002406ed24a4002372b60b840022de9d263400224a9b0bf40021b6a86ba4002122cd5c5400208f0a5c04001ffb67bd04001f67de0d64001ed4655c94001e40f50e74001dadafe794001d1a851b24001c879a3924001bf4c20b64001b61f37304001acf37c7c4001a3cc107740019aa7d898400191844807400188620c1640017f41d54b400176224b1140016d04d678400163e9841940015ad05f80400151baf873400148a657f140013f94119840013683616d40012d7381d240012465455d40011b5c25064001125868e3400109559b1640010054b2224000f754bf2c4000ee59c4194000e55fcd184000dc68fcb24000d3756f3f4000ca841d334000c19641f54000b8abfc3f4000afc2f22b4000a6e051eb40009dff065440009521dd1c40008c478f8140008378076f40007aabd3dc400071e1550b4000691a5af440006055306340005793c04740004eda411340004627301640003d78ae51400034d1764140002c2ccce44000238d7dea40001af6d6364000126342d5400009d992bf4000015af7d83ffff8e492ed400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.counts_at_baseCertificate : PLift (∀ a : Fin 45, a.val.Coprime 45 → counts a.val=wheelStage45.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable45Details.counts_at_base : ∀ a : Fin 45, a.val.Coprime 45 → counts a.val=wheelStage45.count a.val (10^9) := SourceBucketTable45Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density45*fixedSlope (divisorRep i.val) ∧
    density45*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density45 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable45Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density45*fixedSlope (divisorRep i.val) ∧
    density45*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable45Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 1 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 1 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 1 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 1 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 1 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 2 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 2 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 2 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 2 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 2 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 4 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 4 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 4 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 4 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 4 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds7Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 7 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 7 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 7 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds7 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 7 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 7 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds7Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 8 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 8 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 8 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 8 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 8 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds11Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 11 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 11 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 11 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds11 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 11 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 11 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds13Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 13 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 13 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 13 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds13 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 13 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 13 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds13Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds14Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 14 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 14 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 14 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds14 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 14 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 14 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds14Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds16Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 16 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 16 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 16 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds16 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 16 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 16 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds17Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 17 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 17 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 17 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds17 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 17 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 17 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds17Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds19Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 19 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 19 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 19 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds19 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 19 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 19 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds19Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds22Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 22 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 22 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 22 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds22 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 22 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 22 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds22Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds23Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 23 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 23 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 23 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds23 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 23 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 23 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds23Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds26Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 26 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 26 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 26 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds26 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 26 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 26 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds26Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds28Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 28 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 28 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 28 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds28 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 28 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 28 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds28Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds29Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 29 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 29 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 29 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds29 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 29 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 29 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds29Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds31Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 31 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 31 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 31 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds31 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 31 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 31 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds31Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds32Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 32 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 32 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 32 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds32 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 32 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 32 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds32Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds34Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 34 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 34 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 34 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds34 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 34 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 34 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds34Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds37Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 37 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 37 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 37 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds37 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 37 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 37 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds37Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds38Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 38 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 38 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 38 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds38 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 38 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 38 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds38Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds41Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 41 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 41 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 41 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds41 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 41 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 41 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds41Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds43Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 43 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 43 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 43 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds43 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 43 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 43 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds43Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable45Details.bounds44Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 44 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 44 (divisorRep i.val) counts density45 ≤ offsetHigh i.val) :=
  ⟨checkOffset 45 44 counts density45 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable45Details.bounds44 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 45 44 (divisorRep i.val) counts density45 ∧
    storedOffset true 45 44 (divisorRep i.val) counts density45 ≤ offsetHigh i.val := SourceBucketTable45Details.bounds44Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 45) (hc : a.Coprime 45) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density45*fixedSlope b ∧ density45*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 45 a b wheelStage45.count density45 ∧
    fixedOffset true 45 a b wheelStage45.count density45 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 45, r.val.Coprime 45 → offsetLow i.val ≤ storedOffset false 45 r.val (divisorRep i.val) counts density45 ∧
      storedOffset true 45 r.val (divisorRep i.val) counts density45 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 45) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 3 45) h)
    · exact bounds4 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 5 45) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 6 45) h)
    · exact bounds7 i
    · exact bounds8 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 9 45) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 10 45) h)
    · exact bounds11 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 12 45) h)
    · exact bounds13 i
    · exact bounds14 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 15 45) h)
    · exact bounds16 i
    · exact bounds17 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 18 45) h)
    · exact bounds19 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 20 45) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 21 45) h)
    · exact bounds22 i
    · exact bounds23 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 24 45) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 25 45) h)
    · exact bounds26 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 27 45) h)
    · exact bounds28 i
    · exact bounds29 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 30 45) h)
    · exact bounds31 i
    · exact bounds32 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 33 45) h)
    · exact bounds34 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 35 45) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 36 45) h)
    · exact bounds37 i
    · exact bounds38 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 39 45) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 40 45) h)
    · exact bounds41 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 42 45) h)
    · exact bounds43 i
    · exact bounds44 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 45 a (divisorRep i.val) counts density45=fixedOffset u 45 a b wheelStage45.count density45 := by
    rw [← storedOffset_rep u 45 a b counts density45 hb]
    exact storedOffset_eq u density45 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket45

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def discrepancyPrimes45 : List ℕ := [2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
def discrepancyOffset45 := progressionOffset 20283350901814 11719269409937

noncomputable def discrepancyCheck45 (a p : ℕ) :=
  bandPageOk 45 a (discrepancyOffset45 a) 12 35831808000 131710070791 52 p discrepancyPrimes45 wheelStage45.count

def DiscrepancyRange45 (first n : ℕ) : Prop :=
  ∀ a : Fin 45, a.val.Coprime 45 → ∀ i : Fin n, discrepancyCheck45 a.val (first+i.val)=true

theorem discrepancyRange45_join {first l r : ℕ}
    (left : DiscrepancyRange45 first l) (right : DiscrepancyRange45 (first+l) r) :
    DiscrepancyRange45 first (l+r) := by
  intro a ha i
  by_cases h : i.val < l
  · exact left a ha ⟨i.val,h⟩
  · have u := i.isLt
    simpa only [show first+l+(i.val-l)=first+i.val by omega] using right a ha ⟨i.val-l,by omega⟩

theorem discrepancy_prefix45 {limit pages : ℕ} (cover : limit ≤ (45*64)*(pages*2^12))
    (checks : DiscrepancyRange45 0 pages) : RankBand 45 limit wheelStage45.count density45 70 := by
  have shift : ∀ a : Fin 45, 45*(discrepancyOffset45 a.val+1) ≡ a.val [MOD discrepancyPrimes45.prod] := by
    decide +kernel
  exact rankBand_of_pages (ps:=discrepancyPrimes45) (off:=discrepancyOffset45) (k:=12) (pages:=pages)
    (num:=35831808000) (den:=131710070791) (err:=52) wheelStage45.correct (by decide) (by decide)
    (fun a ha => shift ⟨a,ha⟩) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover
    (fun a ha hc p hp => by simpa only [Nat.zero_add,discrepancyCheck45] using checks ⟨a,ha⟩ hc ⟨p,hp⟩)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase51P0S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤85363)
    (value : {v : ℕ // v=(regionSpec51.evaluateLocal 0 2 u regionGeometry51P0S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec51.evaluateLocal 0 2 u regionGeometry51P0S2 d a h).withValue value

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
private noncomputable def lowerPiece : TargetPiece regionSpec51.width (regionSpec51.cell 0 2 false) 0 85363 :=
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
private noncomputable def upperPiece : TargetPiece regionSpec51.width (regionSpec51.cell 0 2 true) 0 85363 :=
  ((((upper0).join ((upper4096).join (upper8192))).join (((upper12288).join (upper16384)).join ((upper20480).join (upper24576)))).join (((upper28672).join ((upper32768).join (upper36864))).join (((upper40960).join (upper45056)).join ((upper49152).join (upper53248))))).join ((((upper57344).join ((upper61440).join (upper65536))).join (((upper69632).join (upper73728)).join ((upper77824).join (upper81920)))).join (((upper83968).join ((upper84992).join (upper85248))).join (((upper85312).join (upper85344)).join ((upper85360).join (upper85362)))))

end Phase51P0S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue51_0_2_false : {v : ℕ // v=phaseCover bandLayout262144 104 32 217 uniformTable51.slope uniformTable51.budget uniformTable51.offset 0 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 2 false Phase51P0S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue51_0_2_true : {v : ℕ // v=phaseCover bandLayout262144 104 32 217 uniformTable51.slope uniformTable51.budget uniformTable51.offset 0 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 2 true Phase51P0S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid45 := referenceWith (r:=25) residueMap45 residueMap45_valid (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceUniformTable45Details
end SourceUniformTable45Details
open SourceUniformTable45Details

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceUniformTable45Details.uniformBounds45 : UniformTable 45 wheelStage45.count density45 273 :=
  UniformTable.ofBounds Bucket45.coefficient Bucket45.offsetLow Bucket45.offsetHigh
    Bucket45.lookup (by decide +kernel) (by decide +kernel)

def uniformTable45 : UniformTable 45 wheelStage45.count density45 273 where
  slope := rawSlope Bucket45.coefficient
  low k := ⌊Bucket45.offsetLow k⌋
  high k := ⌈Bucket45.offsetHigh k⌉
  lookup := uniformBounds45.lookup
  leading := uniformBounds45.leading

theorem uniform_density45 : Density.ErrorBound 45 LogShort.wheel (density45:ℝ) ((88200160/323323:ℚ):ℝ) := by
  convert wheel_density45 using 2 <;> norm_num [density45]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5632 : AtomSource grid45 6 5632 :=
  storeProjection grid45 CommonBands.hb11264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5696 : AtomSource grid45 6 5696 :=
  storeProjection grid45 CommonBands.hb11392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5760 : AtomSource grid45 6 5760 :=
  storeProjection grid45 CommonBands.hb11520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5760 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5824 : AtomSource grid45 6 5824 :=
  storeProjection grid45 CommonBands.hb11648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5888 : AtomSource grid45 6 5888 :=
  storeProjection grid45 CommonBands.hb11776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T5952 : AtomSource grid45 6 5952 :=
  storeProjection grid45 CommonBands.hb11904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6016 : AtomSource grid45 6 6016 :=
  storeProjection grid45 CommonBands.hb12032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T6080 : AtomSource grid45 6 6080 :=
  storeProjection grid45 CommonBands.hb12160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6080 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11264 : AtomSource grid45 6 11264 :=
  storeProjection grid45 CommonBands.hb22528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11328 : AtomSource grid45 6 11328 :=
  storeProjection grid45 CommonBands.hb22656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11392 : AtomSource grid45 6 11392 :=
  storeProjection grid45 CommonBands.hb22784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11456 : AtomSource grid45 6 11456 :=
  storeProjection grid45 CommonBands.hb22912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11520 : AtomSource grid45 6 11520 :=
  storeProjection grid45 CommonBands.hb23040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11520 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11584 : AtomSource grid45 6 11584 :=
  storeProjection grid45 CommonBands.hb23168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11648 : AtomSource grid45 6 11648 :=
  storeProjection grid45 CommonBands.hb23296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T11712 : AtomSource grid45 6 11712 :=
  storeProjection grid45 CommonBands.hb23424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11712 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15360 : AtomSource grid45 6 15360 :=
  storeProjection grid45 CommonBands.hb30720k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15424 : AtomSource grid45 6 15424 :=
  storeProjection grid45 CommonBands.hb30848k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15424 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15488 : AtomSource grid45 6 15488 :=
  storeProjection grid45 CommonBands.hb30976k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15488 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15552 : AtomSource grid45 6 15552 :=
  storeProjection grid45 CommonBands.hb31104k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15552 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15616 : AtomSource grid45 6 15616 :=
  storeProjection grid45 CommonBands.hb31232k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15616 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15680 : AtomSource grid45 5 15680 :=
  storeProjection grid45 CommonBands.hb31360k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15712 : AtomSource grid45 5 15712 :=
  storeProjection grid45 CommonBands.hb31424k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15712 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T15744 : AtomSource grid45 5 15744 :=
  storeProjection grid45 CommonBands.hb31488k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15744 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16848 : AtomSource grid45 4 16848 :=
  storeProjection grid45 CommonBands.hb33696k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16864 : AtomSource grid45 4 16864 :=
  storeProjection grid45 CommonBands.hb33728k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16880 : AtomSource grid45 4 16880 :=
  storeProjection grid45 CommonBands.hb33760k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16896 : AtomSource grid45 4 16896 :=
  storeProjection grid45 CommonBands.hb33792k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16912 : AtomSource grid45 4 16912 :=
  storeProjection grid45 CommonBands.hb33824k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16928 : AtomSource grid45 4 16928 :=
  storeProjection grid45 CommonBands.hb33856k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16944 : AtomSource grid45 4 16944 :=
  storeProjection grid45 CommonBands.hb33888k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published45T16960 : AtomSource grid45 4 16960 :=
  storeProjection grid45 CommonBands.hb33920k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.Boxes PrimePowerAP.Edges

abbrev error45 : ℚ := 88200160/323323

theorem bin_rank45 (rank : RankBand 45 (10^12/367) wheelStage45.count density45 70)
    {a x : ℕ} (ha : a < 45) (hc : a.Coprime 45) (hu : x ≤ 10^12) :
    |(signedRank 45 a x wheelStage45.count:ℚ)-rankModel 45 a x wheelStage45.count density45|≤
      (tailDivs x).card*tierError 70 203 59 (bucketFor (x/10^9)-1) :=
  tier_error_of_range wheelStage45.correct (by decide) (by decide) (by decide) ha hc hu (by decide : 0 < 367)
    uniform_density45 (by decide +kernel) (by decide +kernel) (by decide) rank

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.Boxes PrimePowerAP.Edges

def slope45 (k : ℕ) : ℕ := ⌊Bucket45.coefficient k*2^40⌋₊
def allowance45 (k : ℕ) : ℕ := 273+70*(k-1)+203*min (k-1) 59+⌈(k-1:ℕ)*density45⌉₊
def offset45 (upper : Bool) (k : ℕ) : ℤ :=
  if upper then ⌈Bucket45.offsetHigh k⌉+1 else ⌊Bucket45.offsetLow k⌋-1

namespace SourceBinBounds45Details
end SourceBinBounds45Details
open SourceBinBounds45Details

set_option maxRecDepth 50000 in
private noncomputable def SourceBinBounds45Details.parameters45Certificate : PLift (∀ k : Fin 157,
    (slope45 k.val:ℚ)/2^40=Bucket45.coefficient k.val ∧
    error45+((k.val-1:ℕ):ℚ)*(density45+tierError 70 203 59 (k.val-1)) ≤ allowance45 k.val) :=
  ⟨by
  decide +kernel⟩

private theorem SourceBinBounds45Details.parameters45 : ∀ k : Fin 157,
    (slope45 k.val:ℚ)/2^40=Bucket45.coefficient k.val ∧
    error45+((k.val-1:ℕ):ℚ)*(density45+tierError 70 203 59 (k.val-1)) ≤ allowance45 k.val := SourceBinBounds45Details.parameters45Certificate.down

set_option maxRecDepth 50000 in
private noncomputable def SourceBinBounds45Details.leading45Certificate : PLift (∀ b : Fin 1001, 0 < b.val →
    2^40*(allowance45 (bucketFor b.val)+1) ≤ slope45 (bucketFor b.val)*(b.val*10^9)) :=
  ⟨by
  decide +kernel⟩

private theorem SourceBinBounds45Details.leading45 : ∀ b : Fin 1001, 0 < b.val →
    2^40*(allowance45 (bucketFor b.val)+1) ≤ slope45 (bucketFor b.val)*(b.val*10^9) := SourceBinBounds45Details.leading45Certificate.down

theorem bin_leading45 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    2^40*(allowance45 (bucketFor (n/10^9))+1) ≤ slope45 (bucketFor (n/10^9))*n := by
  have low : 0 < n/10^9 := Nat.div_pos (by omega) (by decide)
  have high : n/10^9 ≤ 1000 := (Nat.div_le_div_right hu).trans (by decide)
  exact (leading45 ⟨n/10^9,by omega⟩ low).trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

theorem bin_model45 (rank : RankBand 45 (10^12/367) wheelStage45.count density45 70)
    {a n j : ℕ} (ha : a < 45) (hc : a.Coprime 45) (hn : 0 < n) (hu : n ≤ 10^12)
    (hj : logBin 262144 n=j) {b : Box} (hb : b=ShortInt.shortBox 262144 45 (10^9) a j) :
    let k := bucketFor (n/10^9)
    (modelLow 262144 b (affineEnd false 262144 j n ((slope45 k:ℚ)/2^40)
        (allowance45 k+1:ℕ) (offset45 false k)) 273 : ℝ) ≤ FiniteBand.psi 45 a n ∧
    FiniteBand.psi 45 a n ≤ (modelHigh 262144 j b (affineEnd true 262144 j n ((slope45 k:ℚ)/2^40)
        (allowance45 k+1:ℕ) (offset45 true k)) 273 : ℝ) := by
  intro k
  have small : n/10^9 ≤ 1000 := (Nat.div_le_div_right hu).trans (by decide)
  have key : k=divisorIndex (n/10^9) := bucketFor_eq small
  have cap := (divisor_rep ⟨n/10^9,by omega⟩).2.2
  change divisorIndex (n/10^9) ≤ 156 at cap
  obtain ⟨slope,budget⟩ := parameters45 ⟨k,by omega⟩
  obtain ⟨sl,su,fl,fu⟩ := Bucket45.lookup ha hc small
  rw [← key] at sl su fl fu
  have low := (Int.floor_le (Bucket45.offsetLow k)).trans fl
  have high := fu.trans (Int.le_ceil (Bucket45.offsetHigh k))
  obtain ⟨l,u⟩ := rounded_points_of_rank_error wheelStage45.correct (by decide) (by decide) (by decide)
    ha hc (by decide +kernel) uniform_density45 (by decide +kernel) (bin_rank45 rank ha hc hu) hn hu hj hb sl su low high budget
  have en : error45 ≤ 273 := by decide +kernel
  have lm {z : ℚ} : modelLow 262144 b z 273 ≤ modelLow 262144 b z error45 := by unfold modelLow; linarith
  have um {z : ℚ} : modelHigh 262144 j b z error45 ≤ modelHigh 262144 j b z 273 := by unfold modelHigh; linarith
  rw [show (slope45 k:ℚ)/2^40=Bucket45.coefficient k from slope]
  simp only [offset45,Bool.false_eq_true,ite_false,ite_true,Int.cast_sub,Int.cast_one,Int.cast_add,Nat.cast_add,Nat.cast_one]
  exact ⟨(Rat.cast_le.mpr lm).trans l,u.trans (Rat.cast_le.mpr um)⟩


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def parameters45 : IntegerParameters := ⟨0x4005931021534005931008ab5a3e0000a605b4c040058977be0140058977a79c59f80000a66b706740057fdfeb2c40057fdfd30e59b20000a6d1c9bd40057648d81640057648bd7a596c0000a738f84f40056cb255c840056cb238eb59260000a7a0c91a4005631c65304005631c45f258e00000a8093e1d40055986d66240055986b360589a0000a87221be40054ff29f3b40054ff27b0a58540000a8dc8fd54005465efac04005465ed8b7580e0000a947aa8c40053ccbedfd40053ccbcb4e57c80000a9b3741740053339446c40053339248a57820000aa1fb36d400529a76841400529a74541573c0000aa8ce1664005201688fb4005201667b356f60000aafb3f814005168677c040051686599756b00000ab6a95ba40050cf6cea840050cf6b2c1566a0000abda69a64005036936ec40050369187156240000ac4cc3114004f9dc09ec4004f9dbe8a655de0000acbfa1194004f04f11b94004f04eeebb55980000ad32c1e24004e6c286994004e6c25f3455520000ada669174004dd37761b4004dd374d88550c0000ae1bf09b4004d3acd1d34004d3acaac054c60000ae9204394004ca22639f4004ca223eb254800000af085e624004c098665f4004c0983f31543a0000af7f469f4004b70ff0924004b70fc64853f40000aff82ace4004ad8893414004ad886aaf53ae0000b072844e4004a4016fd74004a401487253680000b0ed298d40049a7abd1940049a7a9a1a53220000b1686766400490f4445b400490f4247752dc0000b1e3f21a4004876eef2a4004876ecd8f52960000b26102c740047de9d2ad40047de9b2c952500000b2de629a40047466199040047465f71b520a0000b35da5ae40046ae38b7d40046ae364a551c40000b3de86b840046162a3e7400461627be1517e0000b461bd4f400457e23556400457e20ed051380000b4e5a29e40044e62be5f40044e62973550f20000b56aeae3400444e3c27a400444e39dbb50ac0000b5f0e77240043b6584c040043b655e8150660000b677f60b400431e841e7400431e81e9650200000b70078ea4004286b7e8a4004286b5cee4fda0000b789b8f140041eef7abb40041eef5d3e4f940000b81418934004157439c6400415741e344f4e0000b89f9c9040040bf9fe7140040bf9e47a4f080000b92cadf340040281105240040280f35e4ec20000b9bbbcb04003f9092d6e4003f9090eab4e7c0000ba4c6d614003ef929c0a4003ef927ff14e360000badf361d4003e61d1fac4003e61d01574df00000bb73b6fc4003dca8713c4003dca855594daa0000bc0988ca4003d334512f4003d33432da4d640000bca03e8c4003c9c1da034003c9c1ba314d1e0000bd39b0bb4003c04fab0a4003c04f88904cd80000bdd39a224003b6de51694003b6de32554c920000be6eed914003ad6dd29e4003ad6db53e4c4c0000bf0bb1c14003a3fde4794003a3fdca9a4c060000bfa96f9840039a8e406e40039a8e29894bc00000c047ab6e4003912011d54003911ff9584b7a0000c0e8693b400387b3a983400387b38e0e4b340000c18c44c440037e478d9e40037e476ea94aee0000c230a846400374dc0b52400374dbeaab4aa80000c2d61e6340036b71722840036b714e1d4a620000c37d373240036207c031400362079ecd4a1c0000c425fb104003589e5d7b4003589e3d1749d60000c4cf4f2f40034f35e9fd40034f35c7db49900000c57a59e7400345ce6439400345ce4487494a0000c627242f40033c68747240033c6856f949040000c6d6ed17400333037dbe400333035eca48be0000c7888edd4003299eda894003299eb8f148780000c83ad0794003203b2f084003203b0f6648320000c8eef868400316d88165400316d8638f47ec0000c9a5112540030d777e8840030d77617047a60000ca5e7e1c40030417820a4003041762d647600000cb19f9894002fabaa57c4002faba8354471a0000cbdbe8cf4002f15e22ac4002f15dfe8446d40000cc9e96aa4002e803c4e34002e803a2a0468e0000cd65db7b4002deaa81284002deaa5bec46480000ce2f80cd4002d551f7654002d551d4b646020000cefac3eb4002cbfaed254002cbfac87145bc0000cfc956dc4002c2a4a2434002c2a4802f45760000d0999c284002b94fe10d4002b94fbb8245300000d16d5bee4002affd748f4002affd517544ea0000d2468c9f4002a6abd2a44002a6abb1d144a40000d3219dab40029d5a977140029d5a79fb445e0000d3fda2044002940a2c0b4002940a0d1d44180000d4db935a40028abb5f4b40028abb42c643d20000d5bd79074002816dd1304002816db60a438c0000d6a26df2400278211c1d40027820fcab43460000d78978ed40026ed5ab3040026ed5893c43000000d873b77e4002658aa6c24002658a82b642ba0000d95f0c5440025c41ca1840025c41aa5442740000da4ff828400252f95fa9400252f9410d422e0000db420a61400249b32ea2400249b312bc41e80000dc3a07c54002406ed24b4002406eb43541a20000dd36f7b34002372b60b94002372b453e415c0000de36740a40022de9d26440022de9b37841160000df3b3175400224a9b0c0400224a9936440d00000e044048f40021b6a86bb40021b6a6b40408a0000e14fa32d4002122cd5c64002122cbc1040440000e25f8fd7400208f0a5c1400208f08a963ffe0000e373ee964001ffb67bd14001ffb6630a3eed0000e48e75f34001f67de0d74001f67dc9843ddc0000e5adcaad4001ed4655ca4001ed463b253ccb0000e6d06a754001e40f50e84001e40f347f3bba0000e7f4b70e4001dadafe7a4001dadae0833aa90000e921b0164001d1a851b34001d1a8372839980000ea541dc74001c879a3934001c879886a38870000eb9413f24001bf4c20b74001bf4c062c37760000ecd820e44001b61f37314001b61f19f936650000ee1e43524001acf37c7d4001acf3624435540000ef68a5934001a3cc10784001a3cbf7e434430000f0c2d11c40019aa7d89940019aa7c1ae33320000f229381340019184480840019184348032210000f3922c13400188620c1740018861f71f31100000f500566e40017f41d54c40017f41bdf62fff0000f6769c2b400176224b1240017622361a2eee0000f7efaa4740016d04d67940016d04c2f12ddd0000f9715282400163e9841a400163e96ed42ccc0000fafbfbac40015ad05f8140015ad048622bbb0000fc9013f9400151baf874400151bae4b72aaa0000fe34f0bc400148a657f2400148a645d729990000ffdd531840013f94119940013f93fcf1288800010190a31c40013683616e400136834eeb27770001034b8dad40012d7381d340012d736e9f26660001050a5f3f40012465455e4001246532c72555000106d1349240011b5c250740011b5c10e32444000108b1e7ed4001125868e4400112585694233300010aaf97f1400109559b17400109558ba0222200010cb274a240010054b22340010054a465211100010ebffd064000f754bf2d4000f754b4af2000000110d3062d4000ee59c41a4000ee59b7481eef00011303661b4000e55fcd194000e55fc29a1dde0001153a08e64000dc68fcb34000dc68f2741ccd0001178452a24000d3756f404000d37561ac1bbc000119e3accf4000ca841d344000ca840f221aab00011c51ee804000c19641f64000c196317a199a00011ed7f8014000b8abfc404000b8abee89188900012177ad1d4000afc2f22c4000afc2e5de177800012420665f4000a6e051ec4000a6e0444a1667000126fa18b440009dff065540009dfefaca1556000129de721240009521dd1d40009521d128144500012ce4b42d40008c478f8240008c478521133400013003591f40008378077040008377fff8122300013384f08440007aabd3dd40007aabcd2a1112000137277854400071e1550c400071e14ed9100100013adb64c64000691a5af54000691a54d20ef000013eb4213d4000605530644000605528930ddf000142a05da240005793c04840005793b87c0cce000146b6037140004eda411440004eda36a10bbd00014b29a6e64000462730174000462727360aac00014fefac8940003d78ae5240003d78a686099b000154f3920d400034d17642400034d16e66088a00015a60fe2840002c2ccce540002c2cc784077900015ff58dc24000238d7deb4000238d78230668000165df66e340001af6d63740001af6d138055700016c5e27364000126342d6400012633c4a04460001731544d6400009d992c0400009d98e60033500017a8f00604000015af7d94000015af4cc0224000182fd0a543ffff8e492ee3ffff8e48f99011200018c33d3b74000000000013fffffffffff0112000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def parameters45_correctCertificate : PLift (parameters45.Agrees slope45 (fun k => allowance45 k+1) offset45) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem parameters45_correct : parameters45.Agrees slope45 (fun k => allowance45 k+1) offset45 := parameters45_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_2_1_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 2 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters45_correct 2 1 false)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_2_1_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 2 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (trimmedIntegerPhase_eq _ _ _ _ parameters45_correct 2 1 true)
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec45 : RegionSpec 262144 where
  layout := bandLayout262144
  width := 100
  phi := 24
  error := 273
  parameters := parameters45
  slope := slope45
  budget := fun k => allowance45 k+1
  offset := offset45
  agrees := parameters45_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry45P0S2 : regionSpec45.fullGeometry 0 2 :=
  geo262144_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry45P1S0 : regionSpec45.fullGeometry 1 0 :=
  geo262144_1_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase45P0S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤85363)
    (value : {v : ℕ // v=(regionSpec45.evaluateLocal 0 2 u regionGeometry45P0S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec45.evaluateLocal 0 2 u regionGeometry45P0S2 d a h).withValue value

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
private noncomputable def lowerPiece : TargetPiece regionSpec45.width (regionSpec45.cell 0 2 false) 0 85363 :=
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
private noncomputable def upperPiece : TargetPiece regionSpec45.width (regionSpec45.cell 0 2 true) 0 85363 :=
  ((((upper0).join ((upper4096).join (upper8192))).join (((upper12288).join (upper16384)).join ((upper20480).join (upper24576)))).join (((upper28672).join ((upper32768).join (upper36864))).join (((upper40960).join (upper45056)).join ((upper49152).join (upper53248))))).join ((((upper57344).join ((upper61440).join (upper65536))).join (((upper69632).join (upper73728)).join ((upper77824).join (upper81920)))).join (((upper83968).join ((upper84992).join (upper85248))).join (((upper85312).join (upper85344)).join ((upper85360).join (upper85362)))))

end Phase45P0S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_0_2_false : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 0 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 2 false Phase45P0S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue45_0_2_true : {v : ℕ // v=phaseCover bandLayout262144 100 24 273 slope45 (fun k => allowance45 k+1) offset45 0 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout262144 phaseRoom262144 _ _ _ (by decide) _ _ _ 0 2 true Phase45P0S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources106
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket39

namespace SourceBucketTable39Details
end SourceBucketTable39Details
open SourceBucketTable39Details

private def SourceBucketTable39Details.counts (a : ℕ) := lane 32 a 0x5c3f84005c3f7e00000000005c3f83005c3f7b00000000005c3f7f005c3f7f00000000005c3f81005c3f8c0000000000000000005c3f7d00000000005c3f81005c3f7700000000005c3f7e005c3f7d00000000005c3f7a005c3f8100000000005c3f860000000000000000005c3f81005c3f8500000000005c3f8b005c3f8500000000005c3f7f005c3f8200000000005c3f75005c3f8c00000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0xa605b4c00000a66b70670000a6d1c9bd0000a738f84f0000a7a0c91a0000a8093e1d0000a87221be0000a8dc8fd50000a947aa8c0000a9b374170000aa1fb36d0000aa8ce1660000aafb3f810000ab6a95ba0000abda69a60000ac4cc3110000acbfa1190000ad32c1e20000ada669170000ae1bf09b0000ae9204390000af085e620000af7f469f0000aff82ace0000b072844e0000b0ed298d0000b16867660000b1e3f21a0000b26102c70000b2de629a0000b35da5ae0000b3de86b80000b461bd4f0000b4e5a29e0000b56aeae30000b5f0e7720000b677f60b0000b70078ea0000b789b8f10000b81418930000b89f9c900000b92cadf30000b9bbbcb00000ba4c6d610000badf361d0000bb73b6fc0000bc0988ca0000bca03e8c0000bd39b0bb0000bdd39a220000be6eed910000bf0bb1c10000bfa96f980000c047ab6e0000c0e8693b0000c18c44c40000c230a8460000c2d61e630000c37d37320000c425fb100000c4cf4f2f0000c57a59e70000c627242f0000c6d6ed170000c7888edd0000c83ad0790000c8eef8680000c9a511250000ca5e7e1c0000cb19f9890000cbdbe8cf0000cc9e96aa0000cd65db7b0000ce2f80cd0000cefac3eb0000cfc956dc0000d0999c280000d16d5bee0000d2468c9f0000d3219dab0000d3fda2040000d4db935a0000d5bd79070000d6a26df20000d78978ed0000d873b77e0000d95f0c540000da4ff8280000db420a610000dc3a07c50000dd36f7b30000de36740a0000df3b31750000e044048f0000e14fa32d0000e25f8fd70000e373ee960000e48e75f30000e5adcaad0000e6d06a750000e7f4b70e0000e921b0160000ea541dc70000eb9413f20000ecd820e40000ee1e43520000ef68a5930000f0c2d11c0000f22938130000f3922c130000f500566e0000f6769c2b0000f7efaa470000f97152820000fafbfbac0000fc9013f90000fe34f0bc0000ffdd531800010190a31c0001034b8dad0001050a5f3f000106d13492000108b1e7ed00010aaf97f100010cb274a200010ebffd06000110d3062d00011303661b0001153a08e60001178452a2000119e3accf00011c51ee8000011ed7f80100012177ad1d00012420665f000126fa18b4000129de721200012ce4b42d00013003591f00013384f08400013727785400013adb64c600013eb4213d000142a05da2000146b6037100014b29a6e600014fefac89000154f3920d00015a60fe2800015ff58dc2000165df66e300016c5e27360001731544d600017a8f0060000182fd0a5400018c33d3b7000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x400593100fe840058977ad7240057fdfd9dc40057648c4b740056cb241734005631c4f7240055986bf2440054ff287054005465ee46040053ccbd7b8400533392fe0400529a752ba4005201674c24005168664a640050cf6bcbc4005036923484004f9dbf5364004f04efca64004e6c26dfb4004dd375cbc4004d3acb8634004ca224b5e4004c0984d5d4004b70fd7344004ad887ae54004a40157c240049a7aa6c6400490f42fda4004876ed98a40047de9be3b40047466039f40046ae372b5400461628a29400457e21bb340044e62a5ea400444e3abcc40043b656cca400431e82ae44004286b687d40041eef658940041574267f40040bf9ec2040040280fc164003f90917634003ef9288204003e61d0acd4003dca85e104003d3343ca24003c9c1c4664003c04f951c4003b6de3c744003ad6dbe4d4003a3fdd25e40039a8e2fd0400391200027400387b396c640037e477965400374dbf5a240036b7159ed40036207a87e4003589e464f40034f35d0b4400345ce4d0e40033c685e8c4003330366e54003299ec2874003203b17f9400316d86ac340030d77692b400304176d4f4002faba8ec04002f15e0b344002e803ae344002deaa69644002d551e0ec4002cbfad5e94002c2a48c494002b94fc98c4002affd5e074002a6abbdf740029d5a84084002940a17e640028abb4cee4002816dbefa4002782106d240026ed5957a4002658a901040025c41b4bd400252f94a44400249b31ae94002406ebc964002372b4ba440022de9bbda400224a99b5b40021b6a72cc4002122cc2c6400208f0923c4001ffb668a44001f67dcecf4001ed4641af4001e40f3d1c4001dadaea0f4001d1a83f904001c87991a54001bf4c0f4e4001b61f23ee4001acf36b4a4001a3cc004b40019aa7c8f340019184393240018861fca440017f41c4d2400176223d4440016d04c8e2400163e9763540015ad050e4400151baebe2400148a64b1140013f94022a4001368353a140012d7373d84001246538d440011b5c16a2400112585c6d40010955907240010054a8184000f754b5bf4000ee59bafa4000e55fc5974000dc68f5654000d37565964000ca84130c4000c19636654000b8abf1f24000afc2e8464000a6e047a140009dfefdea40009521d52440008c47888740008378010740007aabcd87400071e14f764000691a5589400060552ad040005793b9fb40004eda38fd4000462729e740003d78a832400034d16f0940002c2cc7234000238d786b40001af6d197400012633e4e400009d98f634000015af4ad3ffff8e49040400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x4005931018d540058977b70540057fdfe3c240057648cf4240056cb24c224005631c5a9d40055986c96440054ff291454005465eede140053ccbe13640053339398d400529a75cd9400520167edd400516866e6e40050cf6c70e400503692d474004f9dbfe594004f04f053e4004e6c277ad4004dd37666f4004d3acc3a04004ca22573f4004c09859084004b70fe1844004ad8884334004a40160ee40049a7ab036400490f438f74004876ee33040047de9c8f3400474660d4540046ae37d4540046162946b400457e226c040044e62afe5400444e3b44740043b6575d8400431e833134004286b714a40041eef6fe540041574306e40040bf9f7574004028107b94003f909244d4003ef9293df4003e61d168c4003dca869274003d33448924003c9c1d0e24003c04fa0524003b6de48114003ad6dc9b44003a3fddd2740039a8e3bdf400391200ca2400387b3a1a940037e478448400374dc006540036b71653840036207b3e44003589e50d640034f35ddaa400345ce585d40033c686a2240033303729b4003299ece064003203b24d7400316d8773440030d77763e4003041777f54002faba99814002f15e14eb4002e803b8614002deaa73264002d551eae34002cbfae0164002c2a4973d4002b94fd4244002affd67a14002a6abc61a40029d5a8bf54002940a1f8240028abb54394002816dc67a400278210ef640026ed59c7f4002658a97dc40025c41bd63400252f9530f400249b3248a4002406ec6d84002372b565040022de9c575400224a9a52b40021b6a7c9c4002122ccd6b400208f09c274001ffb6740e4001f67ddaa34001ed464e084001e40f47474001dadaf3304001d1a848bd4001c8799ab84001bf4c18114001b61f2cb64001acf3730b4001a3cc079040019aa7d0f04001918441e740018862050940017f41ce0a40017622444b40016d04d084400163e97d4c40015ad0588b400151baf371400148a652e140013f940b27400136835b1640012d737b4d400124653f5440011b5c1da44001125862ed40010955974a40010054b0104000f754bd014000ee59c1154000e55fcb6b4000dc68fc314000d3756d214000ca841acb4000c1963ebe4000b8abf9304000afc2ef9d4000a6e04ef740009dff044740009521da2d40008c478dcc40008378074b40007aabd449400071e156844000691a5c6540006055315640005793bffa40004eda3f83400046272f3640003d78ae3a400034d174ee40002c2cccbd4000238d7dd940001af6d6eb4000126342f6400009d992b14000015af82d3ffff8e4921d400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.counts_at_baseCertificate : PLift (∀ a : Fin 39, a.val.Coprime 39 → counts a.val=wheelStage39.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable39Details.counts_at_base : ∀ a : Fin 39, a.val.Coprime 39 → counts a.val=wheelStage39.count a.val (10^9) := SourceBucketTable39Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density39*fixedSlope (divisorRep i.val) ∧
    density39*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density39 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable39Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density39*fixedSlope (divisorRep i.val) ∧
    density39*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable39Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 1 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 1 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 1 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 1 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 1 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 2 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 2 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 2 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 2 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 2 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 4 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 4 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 4 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 4 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 4 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds5Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 5 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 5 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 5 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds5 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 5 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 5 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds5Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds7Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 7 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 7 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 7 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds7 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 7 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 7 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds7Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 8 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 8 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 8 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 8 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 8 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds10Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 10 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 10 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 10 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds10 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 10 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 10 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds10Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds11Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 11 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 11 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 11 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds11 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 11 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 11 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds14Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 14 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 14 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 14 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds14 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 14 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 14 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds14Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds16Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 16 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 16 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 16 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds16 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 16 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 16 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds17Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 17 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 17 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 17 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds17 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 17 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 17 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds17Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds19Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 19 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 19 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 19 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds19 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 19 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 19 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds19Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds20Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 20 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 20 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 20 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds20 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 20 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 20 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds20Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds22Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 22 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 22 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 22 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds22 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 22 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 22 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds22Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds23Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 23 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 23 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 23 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds23 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 23 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 23 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds23Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds25Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 25 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 25 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 25 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds25 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 25 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 25 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds25Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds28Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 28 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 28 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 28 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds28 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 28 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 28 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds28Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds29Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 29 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 29 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 29 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds29 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 29 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 29 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds29Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds31Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 31 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 31 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 31 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds31 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 31 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 31 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds31Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds32Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 32 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 32 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 32 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds32 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 32 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 32 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds32Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds34Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 34 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 34 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 34 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds34 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 34 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 34 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds34Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds35Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 35 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 35 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 35 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds35 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 35 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 35 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds35Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds37Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 37 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 37 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 37 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds37 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 37 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 37 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds37Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable39Details.bounds38Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 38 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 38 (divisorRep i.val) counts density39 ≤ offsetHigh i.val) :=
  ⟨checkOffset 39 38 counts density39 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable39Details.bounds38 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 39 38 (divisorRep i.val) counts density39 ∧
    storedOffset true 39 38 (divisorRep i.val) counts density39 ≤ offsetHigh i.val := SourceBucketTable39Details.bounds38Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 39) (hc : a.Coprime 39) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density39*fixedSlope b ∧ density39*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 39 a b wheelStage39.count density39 ∧
    fixedOffset true 39 a b wheelStage39.count density39 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 39, r.val.Coprime 39 → offsetLow i.val ≤ storedOffset false 39 r.val (divisorRep i.val) counts density39 ∧
      storedOffset true 39 r.val (divisorRep i.val) counts density39 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 39) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 3 39) h)
    · exact bounds4 i
    · exact bounds5 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 6 39) h)
    · exact bounds7 i
    · exact bounds8 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 9 39) h)
    · exact bounds10 i
    · exact bounds11 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 12 39) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 13 39) h)
    · exact bounds14 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 15 39) h)
    · exact bounds16 i
    · exact bounds17 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 18 39) h)
    · exact bounds19 i
    · exact bounds20 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 21 39) h)
    · exact bounds22 i
    · exact bounds23 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 24 39) h)
    · exact bounds25 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 26 39) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 27 39) h)
    · exact bounds28 i
    · exact bounds29 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 30 39) h)
    · exact bounds31 i
    · exact bounds32 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 33 39) h)
    · exact bounds34 i
    · exact bounds35 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 36 39) h)
    · exact bounds37 i
    · exact bounds38 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 39 a (divisorRep i.val) counts density39=fixedOffset u 39 a b wheelStage39.count density39 := by
    rw [← storedOffset_rep u 39 a b counts density39 hb]
    exact storedOffset_eq u density39 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket39

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

def evaluateWord : ℕ → ℕ
  | 0 => 0x861861861861861861861861861861861861
  | 1 => 0x7df7df85f7df85f8617df85f86185f861861
  | 2 => 0x85f85f7df85f86185f7e18617e17df7e17e1
  | 3 => 0x7e17e17e17e185f85f85f85f7e17e17e17e1
  | 4 => 0x85f8218217df85f8208207e17df8608607e1
  | 5 => 0x8607e17e18208607df7df82182085f85f821
  | 6 => 0x8617a17a186186179e79e86186185e85e861
  | 7 => 0x7e181f81f8618618208207df7df8608607e1
  | 8 => 0x7e085f7df8208607df86181f82086185f821
  | 9 => 0x7df89f79f7df85f79e8a285f86186285e861
  | 10 => 0x7e18617df85f7df8617df86185f8617df7e1
  | 11 => 0x7e08608208607df86081f86181f82081f821
  | 12 => 0x7df85f8618617df85f85f8617df7df85f861
  | 13 => 0x85f7df7e17e17e186186185f85f85f7df7e1
  | 14 => 0x8607e08207e07e186082185f81f82081f821
  | 15 => 0x8617e185f7df7e185f7e185f7df7e185f861
  | 16 => 0x85f79f89f85f8617a289e8617e17e27de7e1
  | 17 => 0x8607df85f8208607e185f8218207e17df821
  | 18 => 0x86181f81f7e185f8208207e185f7e07e0861
  | 19 => 0x7e18a18a17e185f7a27a285f7e17de7de7e1
  | 20 => 0x7e08618618208607e17e181f8207df7df821
  | 21 => 0x7df82182185f8618208207df85f7e07e0861
  | 22 => 0x7e35c523ba1d7d85f8229a218d8178ee9761
  | 23 => 0x7e27186a88de7dd7266a48e189d626a247a1
  | 24 => 0x7e17df82181f7e07e08218218607e08617e1
  | 25 => 0x7e08208207e07e18208207e1821820820821
  | 26 => 0x7df7e181f8217e07e08218217e08607e1861
  | 27 => 0x7de7289988e27dd71a9a48e179da1a6248a1
  | 28 => 0x7dd5fbe05a237d85c8e29a21758ec81698e1
  | 29 => 0x85da7b2056237e85f8e17a1f8d8148ee9761
  | 30 => 0x85e9286987627e372699c8df89d61aa247a1
  | 31 => 0x85f86181f8217e07e081f81f8607e08617e1
  | 32 => 0x8608208208607df8208207df821820820821
  | 33 => 0x86185f82181f7e07e081f81f7e08607e1861
  | 34 => 0x8629189a875e7e371a69c8df79da266248a1
  | 35 => 0x863a45e3b61d7e85c8217a1f758ef81698e1
  | _ => 0

def evaluate (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 6 j (evaluateWord i) : ℤ) - 32

def recoverWord : ℕ → ℕ
  | 0 => 0x80779aac18dcac179a80780779aac18dcac179a807800c38698800c38698698da0698698da0698698c38800698c38800968968968968
  | 1 => 0x8067acb6680049a8547fa8067acb6680049a8547faa1c80074ca1c80074c9688006989688006988b48005e48b48005e4698698968968
  | 2 => 0x8027d6b66454b667d68028027d6b66454b667d6802a1c3c88b4a1c3c88b49682609689682609688b43c8a1c8b43c8a1c968968968968
  | 3 => 0x80f78875b8008a58787f180f78875b8008a58787f18003c89688003c8968968800698968800698698c38800698c38800698698968968
  | 4 => 0x7eb8cc53f800ac1734815815734ac180053f8cc7eba1c3c88b45e4c3874c96880069869880096874cc385e48b43c8a1c968698698968
  | 5 => 0x7f18788a580075b78880f7f18788a580075b78880f8003c89688003c8968698800968698800968698c38800698c38800698698968968
  | 6 => 0x8057c475bc8875b7c48058057c475bc8875b7c48055e48008b45e48008b49682609689682609688b48005e48b48005e4968968968968
  | 7 => 0x7fa85449a800b667ac8067fa85449a800b667ac806a1c80074ca1c80074c6988009686988009688b48005e48b48005e4698698968968
  | 8 => 0x7f986653f72453f8667f980779aac18dcac179a8078003c8968800c38698968260968698da06989683c8800698c38800698968698968
  | 9 => 0x7fb83c8a53788a583c7fb7fb83c8a53788a583c7fb5e48008b45e48008b4698da0698698da06988b48005e48b48005e4968968968968
  | 10 => 0x7fe82a49abac49a82a7fe8027d6b66454b667d68025e4c3874ca1c3c88b4698da069896826096874cc385e48b43c8a1c698968698968
  | 11 => 0x815734ac180053f8cc7eb7eb8cc53f800ac1734815a1c3c88b45e4c3874c69880096896880069874cc385e48b43c8a1c968698698968
  | 12 => 0x815734ac180053f8cc7eb815734ac180053f8cc7eb5e4c3874c5e4c3874c6988009686988009688b43c8a1c8b43c8a1c698698968968
  | 13 => 0x7fe82a49abac49a82a7fe7fe82a49abac49a82a7fea1c3c88b4a1c3c88b4698da0698698da06988b43c8a1c8b43c8a1c968968968968
  | 14 => 0x7fb83c8a53788a583c7fb8057c475bc8875b7c4805a1c80074c5e48008b4698da069896826096874c800a1c8b48005e4698968698968
  | 15 => 0x7f986653f72453f8667f97f986653f72453f8667f9800c38698800c38698968260968968260968698c38800698c38800968968968968
  | 16 => 0x7fa85449a800b667ac8068067acb6680049a8547fa5e48008b4a1c80074c69880096896880069874c800a1c8b48005e4968698698968
  | 17 => 0x8057c475bc8875b7c48057fb83c8a53788a583c7fba1c80074c5e48008b4968260968698da069874c800a1c8b48005e4698968698968
  | 18 => 0x7f18788a580075b78880f80f78875b8008a58787f1800c386988003c89686988009689688006989683c8800698c38800968698698968
  | 19 => 0x7eb8cc53f800ac17348157eb8cc53f800ac17348155e4c3874c5e4c3874c9688006989688006988b43c8a1c8b43c8a1c698698968968
  | 20 => 0x80f78875b8008a58787f17f18788a580075b78880f800c386988003c89689688006986988009689683c8800698c38800968698698968
  | 21 => 0x8027d6b66454b667d68027fe82a49abac49a82a7fe5e4c3874ca1c3c88b4968260968698da069874cc385e48b43c8a1c698968698968
  | 22 => 0x8067acb6680049a8547fa7fa85449a800b667ac8065e48008b4a1c80074c96880069869880096874c800a1c8b48005e4968698698968
  | 23 => 0x80779aac18dcac179a8077f986653f72453f8667f98003c8968800c38698698da06989682609689683c8800698c38800698968698968
  | _ => 0

def recover (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 12 j (recoverWord i) : ℤ) - 2048

def expression (c i j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 36, recover c t * (evaluate t i * evaluate t j)

def coefficient (c i j : ℕ) : ℤ :=
  if j = residueMap39.difference c i then 8640 else 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid39 := referenceWith (r:=25) residueMap39 residueMap39_valid (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def residueMap25 : ResidueTable 25 :=
  ⟨20,0x18171615131211100e0d0c0b0908070604030201,0x13121110ff0f0e0d0cff0b0a0908ff07060504ff03020100ff,0xa0d0f100e110b0c12010708020503040609130100070a0d080f020510030e11040b06090c1312020b00050a030c0d120f0401060710090e13081103010e0007110a040b0d06080f09020c130512100402010b00060507100a09030c0e0d130812110f050c0f061100031209080b0a011013020d04070e060308010e0f000902070c110a130405120b100d070d02100b0912000f050e0413010a080311060c080e090704120d03000211131006010f0c0a050b09040302010c0b0e0d0013060508071211100f0a0a0f1011120708050613000d0e0b0c01020304090b050a0c0f01061013110200030d120407090e080c061103080a0113040e050f0012090b10020d070d100b120504130a110c070209000f0e010803060e07040d021310010a0b080912030011060f0c050f111208130d0e0c03090a10070506000b010204101205130c02090f08060d0b040a1107000e01031108130e0910070601040f120d0c030a05000b0212130c09060b04110e031005020f080d0a07000113090604030502080701120c0b110e100f0d0a00,by decide,by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def residueMap25_validCertificate : PLift (residueMap25.Valid) :=
  ⟨by
  apply residueMap25.valid_of_checked
  unfold ResidueTable.Checked
  decide +kernel⟩

theorem residueMap25_valid : residueMap25.Valid := residueMap25_validCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceUniformTable39Details
end SourceUniformTable39Details
open SourceUniformTable39Details

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceUniformTable39Details.uniformBounds39 : UniformTable 39 wheelStage39.count density39 208 :=
  UniformTable.ofBounds Bucket39.coefficient Bucket39.offsetLow Bucket39.offsetHigh
    Bucket39.lookup (by decide +kernel) (by decide +kernel)

def uniformTable39 : UniformTable 39 wheelStage39.count density39 208 where
  slope := rawSlope Bucket39.coefficient
  low k := ⌊Bucket39.offsetLow k⌋
  high k := ⌈Bucket39.offsetHigh k⌉
  lookup := uniformBounds39.lookup
  leading := uniformBounds39.leading

theorem uniform_density39 : Density.ErrorBound 39 LogShort.wheel (density39:ℝ) ((66959264/323323:ℚ):ℝ) := by
  convert wheel_density39 using 2 <;> norm_num [density39]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis0Certificate : PLift (∀ i j : Fin 24, expression 0 i.val j.val = coefficient 0 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis0 : ∀ i j : Fin 24, expression 0 i.val j.val = coefficient 0 i.val j.val := basis0Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis1Certificate : PLift (∀ i j : Fin 24, expression 1 i.val j.val = coefficient 1 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis1 : ∀ i j : Fin 24, expression 1 i.val j.val = coefficient 1 i.val j.val := basis1Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis10Certificate : PLift (∀ i j : Fin 24, expression 10 i.val j.val = coefficient 10 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis10 : ∀ i j : Fin 24, expression 10 i.val j.val = coefficient 10 i.val j.val := basis10Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis11Certificate : PLift (∀ i j : Fin 24, expression 11 i.val j.val = coefficient 11 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis11 : ∀ i j : Fin 24, expression 11 i.val j.val = coefficient 11 i.val j.val := basis11Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis12Certificate : PLift (∀ i j : Fin 24, expression 12 i.val j.val = coefficient 12 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis12 : ∀ i j : Fin 24, expression 12 i.val j.val = coefficient 12 i.val j.val := basis12Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis13Certificate : PLift (∀ i j : Fin 24, expression 13 i.val j.val = coefficient 13 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis13 : ∀ i j : Fin 24, expression 13 i.val j.val = coefficient 13 i.val j.val := basis13Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis14Certificate : PLift (∀ i j : Fin 24, expression 14 i.val j.val = coefficient 14 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis14 : ∀ i j : Fin 24, expression 14 i.val j.val = coefficient 14 i.val j.val := basis14Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis15Certificate : PLift (∀ i j : Fin 24, expression 15 i.val j.val = coefficient 15 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis15 : ∀ i j : Fin 24, expression 15 i.val j.val = coefficient 15 i.val j.val := basis15Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis16Certificate : PLift (∀ i j : Fin 24, expression 16 i.val j.val = coefficient 16 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis16 : ∀ i j : Fin 24, expression 16 i.val j.val = coefficient 16 i.val j.val := basis16Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis17Certificate : PLift (∀ i j : Fin 24, expression 17 i.val j.val = coefficient 17 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis17 : ∀ i j : Fin 24, expression 17 i.val j.val = coefficient 17 i.val j.val := basis17Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis18Certificate : PLift (∀ i j : Fin 24, expression 18 i.val j.val = coefficient 18 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis18 : ∀ i j : Fin 24, expression 18 i.val j.val = coefficient 18 i.val j.val := basis18Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis19Certificate : PLift (∀ i j : Fin 24, expression 19 i.val j.val = coefficient 19 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis19 : ∀ i j : Fin 24, expression 19 i.val j.val = coefficient 19 i.val j.val := basis19Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis20Certificate : PLift (∀ i j : Fin 24, expression 20 i.val j.val = coefficient 20 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis20 : ∀ i j : Fin 24, expression 20 i.val j.val = coefficient 20 i.val j.val := basis20Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis22Certificate : PLift (∀ i j : Fin 24, expression 22 i.val j.val = coefficient 22 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis22 : ∀ i j : Fin 24, expression 22 i.val j.val = coefficient 22 i.val j.val := basis22Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis23Certificate : PLift (∀ i j : Fin 24, expression 23 i.val j.val = coefficient 23 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis23 : ∀ i j : Fin 24, expression 23 i.val j.val = coefficient 23 i.val j.val := basis23Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis3Certificate : PLift (∀ i j : Fin 24, expression 3 i.val j.val = coefficient 3 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis3 : ∀ i j : Fin 24, expression 3 i.val j.val = coefficient 3 i.val j.val := basis3Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis5Certificate : PLift (∀ i j : Fin 24, expression 5 i.val j.val = coefficient 5 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis5 : ∀ i j : Fin 24, expression 5 i.val j.val = coefficient 5 i.val j.val := basis5Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis6Certificate : PLift (∀ i j : Fin 24, expression 6 i.val j.val = coefficient 6 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis6 : ∀ i j : Fin 24, expression 6 i.val j.val = coefficient 6 i.val j.val := basis6Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis8Certificate : PLift (∀ i j : Fin 24, expression 8 i.val j.val = coefficient 8 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis8 : ∀ i j : Fin 24, expression 8 i.val j.val = coefficient 8 i.val j.val := basis8Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T0 : AtomSource grid39 6 0 :=
  storeProjection grid39 CommonBands.hb0k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 0 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T64 : AtomSource grid39 6 64 :=
  storeProjection grid39 CommonBands.hb128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 64 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T128 : AtomSource grid39 6 128 :=
  storeProjection grid39 CommonBands.hb256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T192 : AtomSource grid39 6 192 :=
  storeProjection grid39 CommonBands.hb384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T256 : AtomSource grid39 6 256 :=
  storeProjection grid39 CommonBands.hb512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T320 : AtomSource grid39 6 320 :=
  storeProjection grid39 CommonBands.hb640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T384 : AtomSource grid39 6 384 :=
  storeProjection grid39 CommonBands.hb768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T448 : AtomSource grid39 6 448 :=
  storeProjection grid39 CommonBands.hb896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 448 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5632 : AtomSource grid39 6 5632 :=
  storeProjection grid39 CommonBands.hb11264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5696 : AtomSource grid39 6 5696 :=
  storeProjection grid39 CommonBands.hb11392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5760 : AtomSource grid39 6 5760 :=
  storeProjection grid39 CommonBands.hb11520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5760 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5824 : AtomSource grid39 6 5824 :=
  storeProjection grid39 CommonBands.hb11648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5888 : AtomSource grid39 6 5888 :=
  storeProjection grid39 CommonBands.hb11776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5952 : AtomSource grid39 6 5952 :=
  storeProjection grid39 CommonBands.hb11904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6016 : AtomSource grid39 6 6016 :=
  storeProjection grid39 CommonBands.hb12032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6080 : AtomSource grid39 6 6080 :=
  storeProjection grid39 CommonBands.hb12160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6080 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6144 : AtomSource grid39 6 6144 :=
  storeProjection grid39 CommonBands.hb12288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6208 : AtomSource grid39 6 6208 :=
  storeProjection grid39 CommonBands.hb12416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6272 : AtomSource grid39 6 6272 :=
  storeProjection grid39 CommonBands.hb12544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6336 : AtomSource grid39 6 6336 :=
  storeProjection grid39 CommonBands.hb12672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6400 : AtomSource grid39 6 6400 :=
  storeProjection grid39 CommonBands.hb12800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6464 : AtomSource grid39 6 6464 :=
  storeProjection grid39 CommonBands.hb12928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6528 : AtomSource grid39 6 6528 :=
  storeProjection grid39 CommonBands.hb13056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6592 : AtomSource grid39 6 6592 :=
  storeProjection grid39 CommonBands.hb13184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6592 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8192 : AtomSource grid39 6 8192 :=
  storeProjection grid39 CommonBands.hb16384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8256 : AtomSource grid39 6 8256 :=
  storeProjection grid39 CommonBands.hb16512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8320 : AtomSource grid39 6 8320 :=
  storeProjection grid39 CommonBands.hb16640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8384 : AtomSource grid39 6 8384 :=
  storeProjection grid39 CommonBands.hb16768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8448 : AtomSource grid39 6 8448 :=
  storeProjection grid39 CommonBands.hb16896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8448 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8512 : AtomSource grid39 6 8512 :=
  storeProjection grid39 CommonBands.hb17024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8576 : AtomSource grid39 6 8576 :=
  storeProjection grid39 CommonBands.hb17152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8640 : AtomSource grid39 6 8640 :=
  storeProjection grid39 CommonBands.hb17280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8640 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8704 : AtomSource grid39 6 8704 :=
  storeProjection grid39 CommonBands.hb17408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8768 : AtomSource grid39 6 8768 :=
  storeProjection grid39 CommonBands.hb17536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8832 : AtomSource grid39 6 8832 :=
  storeProjection grid39 CommonBands.hb17664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8896 : AtomSource grid39 6 8896 :=
  storeProjection grid39 CommonBands.hb17792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8960 : AtomSource grid39 6 8960 :=
  storeProjection grid39 CommonBands.hb17920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8960 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9024 : AtomSource grid39 6 9024 :=
  storeProjection grid39 CommonBands.hb18048k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9088 : AtomSource grid39 6 9088 :=
  storeProjection grid39 CommonBands.hb18176k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9088 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9152 : AtomSource grid39 6 9152 :=
  storeProjection grid39 CommonBands.hb18304k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9152 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9728 : AtomSource grid39 6 9728 :=
  storeProjection grid39 CommonBands.hb19456k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9728 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9792 : AtomSource grid39 6 9792 :=
  storeProjection grid39 CommonBands.hb19584k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9792 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9856 : AtomSource grid39 6 9856 :=
  storeProjection grid39 CommonBands.hb19712k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9856 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9920 : AtomSource grid39 6 9920 :=
  storeProjection grid39 CommonBands.hb19840k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9920 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9984 : AtomSource grid39 6 9984 :=
  storeProjection grid39 CommonBands.hb19968k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9984 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10048 : AtomSource grid39 6 10048 :=
  storeProjection grid39 CommonBands.hb20096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10112 : AtomSource grid39 6 10112 :=
  storeProjection grid39 CommonBands.hb20224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10176 : AtomSource grid39 6 10176 :=
  storeProjection grid39 CommonBands.hb20352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10176 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1024 : AtomSource grid39 6 1024 :=
  storeProjection grid39 CommonBands.hb2048k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1088 : AtomSource grid39 6 1088 :=
  storeProjection grid39 CommonBands.hb2176k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1088 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1152 : AtomSource grid39 6 1152 :=
  storeProjection grid39 CommonBands.hb2304k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1152 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1216 : AtomSource grid39 6 1216 :=
  storeProjection grid39 CommonBands.hb2432k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1280 : AtomSource grid39 6 1280 :=
  storeProjection grid39 CommonBands.hb2560k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1344 : AtomSource grid39 6 1344 :=
  storeProjection grid39 CommonBands.hb2688k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1408 : AtomSource grid39 6 1408 :=
  storeProjection grid39 CommonBands.hb2816k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1408 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1472 : AtomSource grid39 6 1472 :=
  storeProjection grid39 CommonBands.hb2944k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1472 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10752 : AtomSource grid39 6 10752 :=
  storeProjection grid39 CommonBands.hb21504k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10816 : AtomSource grid39 6 10816 :=
  storeProjection grid39 CommonBands.hb21632k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10880 : AtomSource grid39 6 10880 :=
  storeProjection grid39 CommonBands.hb21760k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10944 : AtomSource grid39 6 10944 :=
  storeProjection grid39 CommonBands.hb21888k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11008 : AtomSource grid39 6 11008 :=
  storeProjection grid39 CommonBands.hb22016k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11072 : AtomSource grid39 6 11072 :=
  storeProjection grid39 CommonBands.hb22144k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11136 : AtomSource grid39 6 11136 :=
  storeProjection grid39 CommonBands.hb22272k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11200 : AtomSource grid39 6 11200 :=
  storeProjection grid39 CommonBands.hb22400k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11200 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11264 : AtomSource grid39 6 11264 :=
  storeProjection grid39 CommonBands.hb22528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11328 : AtomSource grid39 6 11328 :=
  storeProjection grid39 CommonBands.hb22656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11392 : AtomSource grid39 6 11392 :=
  storeProjection grid39 CommonBands.hb22784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11456 : AtomSource grid39 6 11456 :=
  storeProjection grid39 CommonBands.hb22912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11520 : AtomSource grid39 6 11520 :=
  storeProjection grid39 CommonBands.hb23040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11520 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11584 : AtomSource grid39 6 11584 :=
  storeProjection grid39 CommonBands.hb23168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11648 : AtomSource grid39 6 11648 :=
  storeProjection grid39 CommonBands.hb23296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11712 : AtomSource grid39 6 11712 :=
  storeProjection grid39 CommonBands.hb23424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11712 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11776 : AtomSource grid39 6 11776 :=
  storeProjection grid39 CommonBands.hb23552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11840 : AtomSource grid39 6 11840 :=
  storeProjection grid39 CommonBands.hb23680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11904 : AtomSource grid39 6 11904 :=
  storeProjection grid39 CommonBands.hb23808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T11968 : AtomSource grid39 6 11968 :=
  storeProjection grid39 CommonBands.hb23936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12032 : AtomSource grid39 6 12032 :=
  storeProjection grid39 CommonBands.hb24064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12096 : AtomSource grid39 6 12096 :=
  storeProjection grid39 CommonBands.hb24192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12160 : AtomSource grid39 6 12160 :=
  storeProjection grid39 CommonBands.hb24320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12224 : AtomSource grid39 6 12224 :=
  storeProjection grid39 CommonBands.hb24448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12288 : AtomSource grid39 6 12288 :=
  storeProjection grid39 CommonBands.hb24576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12352 : AtomSource grid39 6 12352 :=
  storeProjection grid39 CommonBands.hb24704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12416 : AtomSource grid39 6 12416 :=
  storeProjection grid39 CommonBands.hb24832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12480 : AtomSource grid39 6 12480 :=
  storeProjection grid39 CommonBands.hb24960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12544 : AtomSource grid39 6 12544 :=
  storeProjection grid39 CommonBands.hb25088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12608 : AtomSource grid39 6 12608 :=
  storeProjection grid39 CommonBands.hb25216k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12672 : AtomSource grid39 6 12672 :=
  storeProjection grid39 CommonBands.hb25344k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12736 : AtomSource grid39 6 12736 :=
  storeProjection grid39 CommonBands.hb25472k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12736 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12800 : AtomSource grid39 6 12800 :=
  storeProjection grid39 CommonBands.hb25600k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12864 : AtomSource grid39 6 12864 :=
  storeProjection grid39 CommonBands.hb25728k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12928 : AtomSource grid39 6 12928 :=
  storeProjection grid39 CommonBands.hb25856k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T12992 : AtomSource grid39 6 12992 :=
  storeProjection grid39 CommonBands.hb25984k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13056 : AtomSource grid39 6 13056 :=
  storeProjection grid39 CommonBands.hb26112k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13056 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13120 : AtomSource grid39 6 13120 :=
  storeProjection grid39 CommonBands.hb26240k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13184 : AtomSource grid39 6 13184 :=
  storeProjection grid39 CommonBands.hb26368k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13248 : AtomSource grid39 6 13248 :=
  storeProjection grid39 CommonBands.hb26496k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13248 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13824 : AtomSource grid39 6 13824 :=
  storeProjection grid39 CommonBands.hb27648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13888 : AtomSource grid39 6 13888 :=
  storeProjection grid39 CommonBands.hb27776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13952 : AtomSource grid39 6 13952 :=
  storeProjection grid39 CommonBands.hb27904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14016 : AtomSource grid39 6 14016 :=
  storeProjection grid39 CommonBands.hb28032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14080 : AtomSource grid39 6 14080 :=
  storeProjection grid39 CommonBands.hb28160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14080 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14144 : AtomSource grid39 6 14144 :=
  storeProjection grid39 CommonBands.hb28288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14208 : AtomSource grid39 6 14208 :=
  storeProjection grid39 CommonBands.hb28416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14272 : AtomSource grid39 6 14272 :=
  storeProjection grid39 CommonBands.hb28544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14272 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14336 : AtomSource grid39 6 14336 :=
  storeProjection grid39 CommonBands.hb28672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14400 : AtomSource grid39 6 14400 :=
  storeProjection grid39 CommonBands.hb28800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14464 : AtomSource grid39 6 14464 :=
  storeProjection grid39 CommonBands.hb28928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14528 : AtomSource grid39 6 14528 :=
  storeProjection grid39 CommonBands.hb29056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14592 : AtomSource grid39 6 14592 :=
  storeProjection grid39 CommonBands.hb29184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14656 : AtomSource grid39 6 14656 :=
  storeProjection grid39 CommonBands.hb29312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14720 : AtomSource grid39 6 14720 :=
  storeProjection grid39 CommonBands.hb29440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14784 : AtomSource grid39 6 14784 :=
  storeProjection grid39 CommonBands.hb29568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14784 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1536 : AtomSource grid39 6 1536 :=
  storeProjection grid39 CommonBands.hb3072k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1536 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1600 : AtomSource grid39 6 1600 :=
  storeProjection grid39 CommonBands.hb3200k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1600 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1664 : AtomSource grid39 6 1664 :=
  storeProjection grid39 CommonBands.hb3328k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1664 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1728 : AtomSource grid39 6 1728 :=
  storeProjection grid39 CommonBands.hb3456k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1728 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1792 : AtomSource grid39 6 1792 :=
  storeProjection grid39 CommonBands.hb3584k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1792 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1856 : AtomSource grid39 6 1856 :=
  storeProjection grid39 CommonBands.hb3712k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1856 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1920 : AtomSource grid39 6 1920 :=
  storeProjection grid39 CommonBands.hb3840k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1920 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T1984 : AtomSource grid39 6 1984 :=
  storeProjection grid39 CommonBands.hb3968k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 1984 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15360 : AtomSource grid39 6 15360 :=
  storeProjection grid39 CommonBands.hb30720k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15424 : AtomSource grid39 6 15424 :=
  storeProjection grid39 CommonBands.hb30848k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15424 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15488 : AtomSource grid39 6 15488 :=
  storeProjection grid39 CommonBands.hb30976k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15488 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15552 : AtomSource grid39 6 15552 :=
  storeProjection grid39 CommonBands.hb31104k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15552 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15616 : AtomSource grid39 6 15616 :=
  storeProjection grid39 CommonBands.hb31232k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15616 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15680 : AtomSource grid39 5 15680 :=
  storeProjection grid39 CommonBands.hb31360k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15712 : AtomSource grid39 5 15712 :=
  storeProjection grid39 CommonBands.hb31424k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15712 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15744 : AtomSource grid39 5 15744 :=
  storeProjection grid39 CommonBands.hb31488k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15744 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15776 : AtomSource grid39 5 15776 :=
  storeProjection grid39 CommonBands.hb31552k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15808 : AtomSource grid39 5 15808 :=
  storeProjection grid39 CommonBands.hb31616k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15840 : AtomSource grid39 5 15840 :=
  storeProjection grid39 CommonBands.hb31680k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15872 : AtomSource grid39 5 15872 :=
  storeProjection grid39 CommonBands.hb31744k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15904 : AtomSource grid39 5 15904 :=
  storeProjection grid39 CommonBands.hb31808k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15936 : AtomSource grid39 5 15936 :=
  storeProjection grid39 CommonBands.hb31872k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15968 : AtomSource grid39 5 15968 :=
  storeProjection grid39 CommonBands.hb31936k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16000 : AtomSource grid39 5 16000 :=
  storeProjection grid39 CommonBands.hb32000k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16000 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16032 : AtomSource grid39 5 16032 :=
  storeProjection grid39 CommonBands.hb32064k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16064 : AtomSource grid39 5 16064 :=
  storeProjection grid39 CommonBands.hb32128k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16096 : AtomSource grid39 5 16096 :=
  storeProjection grid39 CommonBands.hb32192k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16128 : AtomSource grid39 5 16128 :=
  storeProjection grid39 CommonBands.hb32256k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16160 : AtomSource grid39 5 16160 :=
  storeProjection grid39 CommonBands.hb32320k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16192 : AtomSource grid39 5 16192 :=
  storeProjection grid39 CommonBands.hb32384k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16224 : AtomSource grid39 5 16224 :=
  storeProjection grid39 CommonBands.hb32448k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16256 : AtomSource grid39 5 16256 :=
  storeProjection grid39 CommonBands.hb32512k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16256 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16288 : AtomSource grid39 5 16288 :=
  storeProjection grid39 CommonBands.hb32576k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16320 : AtomSource grid39 5 16320 :=
  storeProjection grid39 CommonBands.hb32640k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16352 : AtomSource grid39 5 16352 :=
  storeProjection grid39 CommonBands.hb32704k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16384 : AtomSource grid39 4 16384 :=
  storeProjection grid39 CommonBands.hb32768k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16400 : AtomSource grid39 4 16400 :=
  storeProjection grid39 CommonBands.hb32800k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16416 : AtomSource grid39 4 16416 :=
  storeProjection grid39 CommonBands.hb32832k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16432 : AtomSource grid39 4 16432 :=
  storeProjection grid39 CommonBands.hb32864k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16448 : AtomSource grid39 4 16448 :=
  storeProjection grid39 CommonBands.hb32896k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16448 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16464 : AtomSource grid39 4 16464 :=
  storeProjection grid39 CommonBands.hb32928k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16480 : AtomSource grid39 4 16480 :=
  storeProjection grid39 CommonBands.hb32960k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16496 : AtomSource grid39 4 16496 :=
  storeProjection grid39 CommonBands.hb32992k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16512 : AtomSource grid39 4 16512 :=
  storeProjection grid39 CommonBands.hb33024k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16528 : AtomSource grid39 4 16528 :=
  storeProjection grid39 CommonBands.hb33056k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16544 : AtomSource grid39 4 16544 :=
  storeProjection grid39 CommonBands.hb33088k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16560 : AtomSource grid39 4 16560 :=
  storeProjection grid39 CommonBands.hb33120k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16576 : AtomSource grid39 4 16576 :=
  storeProjection grid39 CommonBands.hb33152k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16576 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16720 : AtomSource grid39 4 16720 :=
  storeProjection grid39 CommonBands.hb33440k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16736 : AtomSource grid39 4 16736 :=
  storeProjection grid39 CommonBands.hb33472k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16736 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16752 : AtomSource grid39 4 16752 :=
  storeProjection grid39 CommonBands.hb33504k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16768 : AtomSource grid39 4 16768 :=
  storeProjection grid39 CommonBands.hb33536k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16784 : AtomSource grid39 4 16784 :=
  storeProjection grid39 CommonBands.hb33568k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16784 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16800 : AtomSource grid39 4 16800 :=
  storeProjection grid39 CommonBands.hb33600k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16816 : AtomSource grid39 4 16816 :=
  storeProjection grid39 CommonBands.hb33632k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16832 : AtomSource grid39 4 16832 :=
  storeProjection grid39 CommonBands.hb33664k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16832 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17104 : AtomSource grid39 3 17104 :=
  storeProjection grid39 CommonBands.hb34208k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17112 : AtomSource grid39 3 17112 :=
  storeProjection grid39 CommonBands.hb34224k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17120 : AtomSource grid39 3 17120 :=
  storeProjection grid39 CommonBands.hb34240k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17128 : AtomSource grid39 3 17128 :=
  storeProjection grid39 CommonBands.hb34256k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17136 : AtomSource grid39 3 17136 :=
  storeProjection grid39 CommonBands.hb34272k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17144 : AtomSource grid39 3 17144 :=
  storeProjection grid39 CommonBands.hb34288k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17152 : AtomSource grid39 3 17152 :=
  storeProjection grid39 CommonBands.hb34304k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17152 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17160 : AtomSource grid39 3 17160 :=
  storeProjection grid39 CommonBands.hb34320k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17160 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2048 : AtomSource grid39 6 2048 :=
  storeProjection grid39 CommonBands.hb4096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2112 : AtomSource grid39 6 2112 :=
  storeProjection grid39 CommonBands.hb4224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2176 : AtomSource grid39 6 2176 :=
  storeProjection grid39 CommonBands.hb4352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2240 : AtomSource grid39 6 2240 :=
  storeProjection grid39 CommonBands.hb4480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2304 : AtomSource grid39 6 2304 :=
  storeProjection grid39 CommonBands.hb4608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2368 : AtomSource grid39 6 2368 :=
  storeProjection grid39 CommonBands.hb4736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2432 : AtomSource grid39 6 2432 :=
  storeProjection grid39 CommonBands.hb4864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2496 : AtomSource grid39 6 2496 :=
  storeProjection grid39 CommonBands.hb4992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2496 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17168 : AtomSource grid39 3 17168 :=
  storeProjection grid39 CommonBands.hb34336k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17176 : AtomSource grid39 3 17176 :=
  storeProjection grid39 CommonBands.hb34352k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17184 : AtomSource grid39 3 17184 :=
  storeProjection grid39 CommonBands.hb34368k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17192 : AtomSource grid39 3 17192 :=
  storeProjection grid39 CommonBands.hb34384k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17200 : AtomSource grid39 3 17200 :=
  storeProjection grid39 CommonBands.hb34400k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17208 : AtomSource grid39 3 17208 :=
  storeProjection grid39 CommonBands.hb34416k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17216 : AtomSource grid39 3 17216 :=
  storeProjection grid39 CommonBands.hb34432k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17224 : AtomSource grid39 3 17224 :=
  storeProjection grid39 CommonBands.hb34448k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17232 : AtomSource grid39 3 17232 :=
  storeProjection grid39 CommonBands.hb34464k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17240 : AtomSource grid39 3 17240 :=
  storeProjection grid39 CommonBands.hb34480k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17248 : AtomSource grid39 3 17248 :=
  storeProjection grid39 CommonBands.hb34496k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17256 : AtomSource grid39 3 17256 :=
  storeProjection grid39 CommonBands.hb34512k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17264 : AtomSource grid39 3 17264 :=
  storeProjection grid39 CommonBands.hb34528k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17272 : AtomSource grid39 3 17272 :=
  storeProjection grid39 CommonBands.hb34544k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17280 : AtomSource grid39 3 17280 :=
  storeProjection grid39 CommonBands.hb34560k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17288 : AtomSource grid39 3 17288 :=
  storeProjection grid39 CommonBands.hb34576k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17288 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17360 : AtomSource grid39 3 17360 :=
  storeProjection grid39 CommonBands.hb34720k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17368 : AtomSource grid39 1 17368 :=
  storeProjection grid39 CommonBands.hb34736k2 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17368 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2560 : AtomSource grid39 6 2560 :=
  storeProjection grid39 CommonBands.hb5120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2624 : AtomSource grid39 6 2624 :=
  storeProjection grid39 CommonBands.hb5248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2688 : AtomSource grid39 6 2688 :=
  storeProjection grid39 CommonBands.hb5376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2688 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2752 : AtomSource grid39 6 2752 :=
  storeProjection grid39 CommonBands.hb5504k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2816 : AtomSource grid39 6 2816 :=
  storeProjection grid39 CommonBands.hb5632k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2880 : AtomSource grid39 6 2880 :=
  storeProjection grid39 CommonBands.hb5760k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T2944 : AtomSource grid39 6 2944 :=
  storeProjection grid39 CommonBands.hb5888k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3008 : AtomSource grid39 6 3008 :=
  storeProjection grid39 CommonBands.hb6016k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3008 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3072 : AtomSource grid39 6 3072 :=
  storeProjection grid39 CommonBands.hb6144k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3136 : AtomSource grid39 6 3136 :=
  storeProjection grid39 CommonBands.hb6272k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3200 : AtomSource grid39 6 3200 :=
  storeProjection grid39 CommonBands.hb6400k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3264 : AtomSource grid39 6 3264 :=
  storeProjection grid39 CommonBands.hb6528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3328 : AtomSource grid39 6 3328 :=
  storeProjection grid39 CommonBands.hb6656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3392 : AtomSource grid39 6 3392 :=
  storeProjection grid39 CommonBands.hb6784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3456 : AtomSource grid39 6 3456 :=
  storeProjection grid39 CommonBands.hb6912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3520 : AtomSource grid39 6 3520 :=
  storeProjection grid39 CommonBands.hb7040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3520 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3584 : AtomSource grid39 6 3584 :=
  storeProjection grid39 CommonBands.hb7168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3648 : AtomSource grid39 6 3648 :=
  storeProjection grid39 CommonBands.hb7296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3712 : AtomSource grid39 6 3712 :=
  storeProjection grid39 CommonBands.hb7424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3712 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3776 : AtomSource grid39 6 3776 :=
  storeProjection grid39 CommonBands.hb7552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3840 : AtomSource grid39 6 3840 :=
  storeProjection grid39 CommonBands.hb7680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3904 : AtomSource grid39 6 3904 :=
  storeProjection grid39 CommonBands.hb7808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T3968 : AtomSource grid39 6 3968 :=
  storeProjection grid39 CommonBands.hb7936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4032 : AtomSource grid39 6 4032 :=
  storeProjection grid39 CommonBands.hb8064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4032 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4096 : AtomSource grid39 6 4096 :=
  storeProjection grid39 CommonBands.hb8192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4160 : AtomSource grid39 6 4160 :=
  storeProjection grid39 CommonBands.hb8320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4224 : AtomSource grid39 6 4224 :=
  storeProjection grid39 CommonBands.hb8448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4288 : AtomSource grid39 6 4288 :=
  storeProjection grid39 CommonBands.hb8576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4352 : AtomSource grid39 6 4352 :=
  storeProjection grid39 CommonBands.hb8704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4416 : AtomSource grid39 6 4416 :=
  storeProjection grid39 CommonBands.hb8832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4480 : AtomSource grid39 6 4480 :=
  storeProjection grid39 CommonBands.hb8960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4544 : AtomSource grid39 6 4544 :=
  storeProjection grid39 CommonBands.hb9088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4544 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4608 : AtomSource grid39 6 4608 :=
  storeProjection grid39 CommonBands.hb9216k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4672 : AtomSource grid39 6 4672 :=
  storeProjection grid39 CommonBands.hb9344k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4736 : AtomSource grid39 6 4736 :=
  storeProjection grid39 CommonBands.hb9472k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4736 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4800 : AtomSource grid39 6 4800 :=
  storeProjection grid39 CommonBands.hb9600k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4864 : AtomSource grid39 6 4864 :=
  storeProjection grid39 CommonBands.hb9728k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4928 : AtomSource grid39 6 4928 :=
  storeProjection grid39 CommonBands.hb9856k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T4992 : AtomSource grid39 6 4992 :=
  storeProjection grid39 CommonBands.hb9984k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5056 : AtomSource grid39 6 5056 :=
  storeProjection grid39 CommonBands.hb10112k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5056 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def parameters39 : IntegerParameters := ⟨0x4005931018d6400593100fe77ec20000a605b4c040058977b70640058977ad717df20000a66b706740057fdfe3c340057fdfd9db7d220000a6d1c9bd40057648cf4340057648c4b67c520000a738f84f40056cb24c2340056cb241727b820000a7a0c91a4005631c5a9e4005631c4f717ab20000a8093e1d40055986c96540055986bf2379e20000a87221be40054ff2914640054ff2870479120000a8dc8fd54005465eede24005465ee45f78420000a947aa8c40053ccbe13740053ccbd7b777720000a9b3741740053339398e400533392fdf76a20000aa1fb36d400529a75cda400529a752b975d20000aa8ce166400520167ede4005201674c175020000aafb3f81400516866e6f4005168664a574320000ab6a95ba40050cf6c70f40050cf6bcbb73620000abda69a6400503692d4840050369234772920000ac4cc3114004f9dbfe5a4004f9dbf53571c20000acbfa1194004f04f053f4004f04efca570f20000ad32c1e24004e6c277ae4004e6c26dfa70220000ada669174004dd3766704004dd375cbb6f520000ae1bf09b4004d3acc3a14004d3acb8626e820000ae9204394004ca2257404004ca224b5d6db20000af085e624004c09859094004c0984d5c6ce20000af7f469f4004b70fe1854004b70fd7336c120000aff82ace4004ad8884344004ad887ae46b420000b072844e4004a40160ef4004a40157c16a720000b0ed298d40049a7ab03740049a7aa6c569a20000b1686766400490f438f8400490f42fd968d20000b1e3f21a4004876ee3314004876ed98968020000b26102c740047de9c8f440047de9be3a67320000b2de629a400474660d4640047466039e66620000b35da5ae40046ae37d4640046ae372b465920000b3de86b840046162946c400461628a2864c20000b461bd4f400457e226c1400457e21bb263f20000b4e5a29e40044e62afe640044e62a5e963220000b56aeae3400444e3b448400444e3abcb62520000b5f0e77240043b6575d940043b656cc961820000b677f60b400431e83314400431e82ae360b20000b70078ea4004286b714b4004286b687c5fe20000b789b8f140041eef6fe640041eef65885f120000b814189340041574306f40041574267e5e420000b89f9c9040040bf9f75840040bf9ec1f5d720000b92cadf34004028107ba40040280fc155ca20000b9bbbcb04003f909244e4003f90917625bd20000ba4c6d614003ef9293e04003ef92881f5b020000badf361d4003e61d168d4003e61d0acc5a320000bb73b6fc4003dca869284003dca85e0f59620000bc0988ca4003d33448934003d3343ca158920000bca03e8c4003c9c1d0e34003c9c1c46557c20000bd39b0bb4003c04fa0534003c04f951b56f20000bdd39a224003b6de48124003b6de3c7356220000be6eed914003ad6dc9b54003ad6dbe4c55520000bf0bb1c14003a3fddd284003a3fdd25d54820000bfa96f9840039a8e3be040039a8e2fcf53b20000c047ab6e400391200ca340039120002652e20000c0e8693b400387b3a1aa400387b396c552120000c18c44c440037e47844940037e47796451420000c230a846400374dc0066400374dbf5a150720000c2d61e6340036b71653940036b7159ec4fa20000c37d373240036207b3e540036207a87d4ed20000c425fb104003589e50d74003589e464e4e020000c4cf4f2f40034f35ddab40034f35d0b34d320000c57a59e7400345ce585e400345ce4d0d4c620000c627242f40033c686a2340033c685e8b4b920000c6d6ed1740033303729c4003330366e44ac20000c7888edd4003299ece074003299ec28649f20000c83ad0794003203b24d84003203b17f849220000c8eef868400316d87735400316d86ac248520000c9a5112540030d77763f40030d77692a47820000ca5e7e1c4003041777f6400304176d4e46b20000cb19f9894002faba99824002faba8ebf45e20000cbdbe8cf4002f15e14ec4002f15e0b3345120000cc9e96aa4002e803b8624002e803ae3344420000cd65db7b4002deaa73274002deaa696343720000ce2f80cd4002d551eae44002d551e0eb42a20000cefac3eb4002cbfae0174002cbfad5e841d20000cfc956dc4002c2a4973e4002c2a48c4841020000d0999c284002b94fd4254002b94fc98b40320000d16d5bee4002affd67a24002affd5e063f620000d2468c9f4002a6abc61b4002a6abbdf63e920000d3219dab40029d5a8bf640029d5a84073dc20000d3fda2044002940a1f834002940a17e53cf20000d4db935a40028abb543a40028abb4ced3c220000d5bd79074002816dc67b4002816dbef93b520000d6a26df2400278210ef74002782106d13a820000d78978ed40026ed59c8040026ed5957939b20000d873b77e4002658a97dd4002658a900f38e20000d95f0c5440025c41bd6440025c41b4bc38120000da4ff828400252f95310400252f94a4337420000db420a61400249b3248b400249b31ae836720000dc3a07c54002406ec6d94002406ebc9535a20000dd36f7b34002372b56514002372b4ba334d20000de36740a40022de9c57640022de9bbd934020000df3b3175400224a9a52c400224a99b5a33320000e044048f40021b6a7c9d40021b6a72cb32620000e14fa32d4002122ccd6c4002122cc2c531920000e25f8fd7400208f09c28400208f0923b30c20000e373ee964001ffb6740f4001ffb668a32ff20000e48e75f34001f67ddaa44001f67dcece2f220000e5adcaad4001ed464e094001ed4641ae2e520000e6d06a754001e40f47484001e40f3d1b2d820000e7f4b70e4001dadaf3314001dadaea0e2cb20000e921b0164001d1a848be4001d1a83f8f2be20000ea541dc74001c8799ab94001c87991a42b120000eb9413f24001bf4c18124001bf4c0f4d2a420000ecd820e44001b61f2cb74001b61f23ed29720000ee1e43524001acf3730c4001acf36b4928a20000ef68a5934001a3cc07914001a3cc004a27d20000f0c2d11c40019aa7d0f140019aa7c8f227020000f22938134001918441e840019184393126320000f3922c1340018862050a40018861fca325620000f500566e40017f41ce0b40017f41c4d124920000f6769c2b40017622444c400176223d4323c20000f7efaa4740016d04d08540016d04c8e122f20000f9715282400163e97d4d400163e9763422220000fafbfbac40015ad0588c40015ad050e321520000fc9013f9400151baf372400151baebe120820000fe34f0bc400148a652e2400148a64b101fb20000ffdd531840013f940b2840013f9402291ee200010190a31c400136835b174001368353a01e120001034b8dad40012d737b4e40012d7373d71d420001050a5f3f400124653f554001246538d31c72000106d1349240011b5c1da540011b5c16a11ba2000108b1e7ed4001125862ee400112585c6c1ad200010aaf97f140010955974b4001095590711a0200010cb274a240010054b01140010054a817193200010ebffd064000f754bd024000f754b5be1862000110d3062d4000ee59c1164000ee59baf9179200011303661b4000e55fcb6c4000e55fc59616c20001153a08e64000dc68fc324000dc68f56415f20001178452a24000d3756d224000d37565951522000119e3accf4000ca841acc4000ca84130b145200011c51ee804000c1963ebf4000c1963664138200011ed7f8014000b8abf9314000b8abf1f112b200012177ad1d4000afc2ef9e4000afc2e84511e200012420665f4000a6e04ef84000a6e047a01112000126fa18b440009dff044840009dfefde91042000129de721240009521da2e40009521d5230f7200012ce4b42d40008c478dcd40008c4788860ea200013003591f40008378074c4000837801060dd200013384f08440007aabd44a40007aabcd860d02000137277854400071e15685400071e14f750c3200013adb64c64000691a5c664000691a55880b6200013eb4213d400060553157400060552acf0a92000142a05da240005793bffb40005793b9fa09c2000146b6037140004eda3f8440004eda38fc08f200014b29a6e6400046272f374000462729e6082200014fefac8940003d78ae3b40003d78a8310752000154f3920d400034d174ef400034d16f08068200015a60fe2840002c2cccbe40002c2cc72205b200015ff58dc24000238d7dda4000238d786a04e2000165df66e340001af6d6ec40001af6d196041200016c5e27364000126342f7400012633e4d03420001731544d6400009d992b2400009d98f62027200017a8f00604000015af82e4000015af4ac01a2000182fd0a543ffff8e4921e3ffff8e4903f00d100018c33d3b74000000000013fffffffffff00d1000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def parameters39_correctCertificate : PLift (parameters39.Agrees uniformTable39.slope uniformTable39.budget uniformTable39.offset) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem parameters39_correct : parameters39.Agrees uniformTable39.slope uniformTable39.budget uniformTable39.offset := parameters39_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec39 : RegionSpec 262144 where
  layout := bandLayout262144
  width := 104
  phi := 24
  error := 208
  parameters := parameters39
  slope := uniformTable39.slope
  budget := uniformTable39.budget
  offset := uniformTable39.offset
  agrees := parameters39_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry39P1S0 : regionSpec39.fullGeometry 1 0 :=
  geo262144_1_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P1S0G0Details
end SourceIntervalBlock39P1S0G0Details
open SourceIntervalBlock39P1S0G0Details

private noncomputable def SourceIntervalBlock39P1S0G0Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 65528) :=
  regionSpec39.evaluateLocal 1 0 u regionGeometry39P1S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partFalse0 := (block false 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partFalse1 := (block false 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partFalse2 := (block false 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partFalse3 := (block false 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partFalse4 := (block false 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partFalse5 := (block false 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partFalse6 := (block false 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partFalse7 := (block false 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P1S0G0False : TargetPiece regionSpec39.width (regionSpec39.cell 1 0 false) 0 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partTrue0 := (block true 0 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partTrue1 := (block true 4096 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partTrue2 := (block true 8192 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partTrue3 := (block true 12288 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partTrue4 := (block true 16384 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partTrue5 := (block true 20480 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partTrue6 := (block true 24576 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G0Details.partTrue7 := (block true 28672 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P1S0G0True : TargetPiece regionSpec39.width (regionSpec39.cell 1 0 true) 0 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock39P1S0G1Details
end SourceIntervalBlock39P1S0G1Details
open SourceIntervalBlock39P1S0G1Details

private noncomputable def SourceIntervalBlock39P1S0G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 65528) :=
  regionSpec39.evaluateLocal 1 0 u regionGeometry39P1S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partFalse7 := (block false 61440 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P1S0G1False : TargetPiece regionSpec39.width (regionSpec39.cell 1 0 false) 32768 30720 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock39P1S0G1Details.partTrue7 := (block true 61440 11 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock39P1S0G1True : TargetPiece regionSpec39.width (regionSpec39.cell 1 0 true) 32768 30720 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

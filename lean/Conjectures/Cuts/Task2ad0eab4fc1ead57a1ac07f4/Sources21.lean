import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket33

namespace SourceBucketTable33Details
end SourceBucketTable33Details
open SourceBucketTable33Details

private def SourceBucketTable33Details.counts (a : ℕ) := lane 32 a 0x6eb29f006eb29e00000000006eb28e006eb2a200000000006eb29d006eb29600000000006eb29a0000000000000000006eb294006eb29c00000000006eb299006eb29900000000006eb295006eb2990000000000000000006eb29600000000006eb2a8006eb29c00000000006eb2a2006eb29800000000006eb296006eb2a000000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0xc73a0c190000c7b4207c0000c82ef2160000c8aac3930000c92757b80000c9a4b0f00000ca228ee40000caa246320000cb22cca80000cba424e80000cc260a830000cca90e7b0000cd2d7f680000cdb31a120000ce394b940000cec283ae0000cf4c5aea0000cfd682420000d0614ae90000d0ee53ed0000d17c05110000d20a0adc0000d298bb260000d329ccf70000d3bc9ec40000d44fcb760000d4e3af470000d577ef520000d60e03550000d6a476530000d73d2d370000d7d7d4dd0000d87549920000d9138ff10000d9b380430000da5448ef0000daf65a740000db9a2ab20000dc3eddee0000dce4ea4a0000dd8c557a0000de359d8a0000dee148d40000df8ee9a80000e03f0dbd0000e0f141fc0000e1a50a8c0000e259e4a80000e31207470000e3cab8f60000e4851d150000e5413bb40000e5fe85ea0000e6bc67510000e77d4b140000e841ec1f0000e90730540000e9cdbe100000ea96423c0000eb60c6e00000ec2bf89f0000ecf938ae0000edc891d20000ee9b82e90000ef70ab6f0000f04693c40000f11ec3b00000f1f947c70000f2d7ca890000f3b8c50a0000f4a17dc50000f58b1b330000f67a3a940000f76c34290000f8601e4d0000f95801d50000fa51ee960000fb5007ea0000fc54a8bf0000fd5b8a000000fe638f380000ff6de4060001007cf7a20001018fb723000102a4f783000103be0f64000104d87532000105f990300001071c0c7500010845a2ec00010975293d00010aa7be7300010be0a1c000010d1e6bdf00010e5f909c00010fa5dfcf000110f184b4000112448d8a0001139d599c000114fa195900011658dbaa000117c2068100011931bd5500011ab1b18900011c368ddf00011dbdea6300011f4a604a000120e9c7bb00012297dce40001244901b10001260067b7000127c1883400012985ff8900012b54c96800012d2e613500012f134b2b0001310c54150001330996ea00013513f6ef0001372776d00001393fa57e00013b61724900013da2498300014005e9880001426fbf29000144e662d400014763a10300014a04142100014cac0aae00014f6b965c0001524468f90001552f1e34000158365cce00015b5c695600015e8d47a6000161f8ea710001657155b00001691271d000016cd0d15800017105ed6b000175629065000179d4128800017e71c17c00018326d6c20001880d9dbb00018d652eae0001931f9bd80001992448dd00019fa797630001a659dd4f0001ad727b770001b53dc8a80001bd4cb9000001c64533a70001d062d9310001db716476000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x4006b079ad7f4006a4f603e24006997305c440068df0ece94006826f826b400676eec70a40066b6e803640065fefd6a840065471e0a0400648f49f5c40063d77d5c4400631fbfec6400626815a6840061b07ae0640060f8e7e9040060417c6954005f8a18f674005ed2b97844005e1b61f844005d64271444005cacf47194005bf5c5d924005b3e9f8c04005a87969fa40059d0a2e5b4005919b37f04005862cca2a40057abea13d40056f51d37e400563e54c264005587a6bc540054d10f119400541a974274005364289e840052adcc87240051f779b9540051413508c400508b034e64004fd4db2a74004f1ec17384004e68b63a34004db2bebc24004cfcdffef4004c471550f4004b91640ea4004adbc76914004a263a6424004970b7ef340048bb555114004805f81ce4004750ab1a2400469b6e73f40045e63cb7b400453110845400447c002fb40043c711e20400431229312400425d4c12f40041a8806e240040f3c6576400403f123084003f8a6fe514003ed5df9af4003e216dab74003d6d0e53d4003cb8b52c64003c046ec674003b503b69e4003a9c280f440039e82841c4003934647404003880a768340037cd1398c400371994cf44003666242ba40035b2d019a40034ff8a99c400344c6264540033996725740032e67b259400323396d044003180c1daf40030ce0c302400301b6e61a4002f68e0b634002eb66b5684002e03fe2b94002d51ba85b4002c9f7f5fb4002bed6f05b4002b3b819ec4002a89a5e5040029d7ee52640029265242f4002874c8d0c40027c35ba8d40027120b3814002660e1c3240025afd62b840024fedeb05400244df175c400239d380b040022ec9e79f400223c51603400218c1ac9340020dbef985400202bdb54f4001f7c19a924001ecc9574b4001e1d1de3c4001d6dbfb2a4001cbe8854a4001c0f5e16e4001b605bcb74001ab1825ff4001a02d2c0140019546b32d40018a6125e340017f7e69b94001749d97df400169bdbdcb40015edfdcda400154081a6740014936d46340013e66abca40013398c8d8400128cc0d8040011e0545324001133fb7de4001087df23c4000fdc013c84000f304e45c4000e84ddbdc4000dd9b22ef4000d2e9e4204000c840565f4000bd98636d4000b2f5657c4000a855d6b440009dc33514400093349178400088a7fae640007e1f9b3340007399676f40006917ad1740005e9f79414000542eff77400049c3fd3b40003f61b9f14000350289fc40002aa9c4f34000205b629340001610b13340000bd1deb8400001a0598a3ffff778ad19400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x4006b079b7a24006a4f6102e4006997311a140068df0f9da4006826f8fcb400676eed37140066b6e8c9c40065fefe2bc40065471ec2a400648f4aa0940063d77deb0400631fc073040062681627f40061b07b68c40060f8e86de40060417ceda4005f8a197c74005ed2ba06e4005e1b62a5c4005d6427b414005cacf4f954005bf5c67704005b3ea037b4005a87972c640059d0a37ed4005919b40c14005862cd2e040057abeaa6040056f51dc86400563e555274005587a75d840054d10fc07400541a97df64005364292cd40052adcd17240051f77a4e74005141359b9400508b03def4004fd4dbab14004f1ec1f654004e68b6bd04004db2bf2de4004cfce069e4004c4715c154004b91649134004adbc7fad4004a263b0a54004970b87a240048bb55e094004805f8ae14004750aba63400469b6eed940045e63d35f400453110f36400447c00a3d40043c712477400431229bcf400425d4caaa40041a880fda40040f3c6f47400403f12cd94003f8a707634003ed5e02524003e216e3fb4003d6d0eda94003cb8b5bb84003c046f5aa4003b503be654003a9c289ca40039e828cb0400393464f594003880a7e7a40037cd1406040037199544f400366624a3140035b2d09f840034ff8b174400344c62d7b40033996797140032e67b99a4003233973b34003180c251440030ce0cb08400301b6ed644002f68e105d4002eb66ba994002e03fe79a4002d51bae5e4002c9f7fbe84002bed6f71d4002b3b820f84002a89a675640029d7eeda7400292652d1a4002874c950840027c35c08e40027120b9b74002660e22ed40025afd6a1340024fedf33d400244df1ef5400239d3889840022ec9ef6c400223c51ea4400218c1b4af40020dbf00a1400202bdbca14001f7c1a2d14001ecc9617e4001e1d1e8d84001d6dc06494001cbe88f7c4001c0f5eb374001b605c5fc4001ab182e984001a02d356040019546bcc040018a61301340017f7e72e34001749da087400169bdc75d40015edfe47c4001540822c940014936dcab40013e66b41840013398d126400128cc14e540011e054d2f4001133fc05c4001087df9514000fdc01a054000f304ea144000e84de0d34000dd9b295d4000d2e9eadc4000c8405c734000bd9868814000b2f56a954000a855db8e40009dc33a6e4000933495ed400088a7fe8740007e1f9f85400073996bc140006917afb140005e9f7bef4000542f02b1400049c4009d40003f61bd87400035028d7840002aa9c9154000205b66ff40001610b54c40000bd1e30a400001a05ce63ffff778af35400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.counts_at_baseCertificate : PLift (∀ a : Fin 33, a.val.Coprime 33 → counts a.val=wheelStage33.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable33Details.counts_at_base : ∀ a : Fin 33, a.val.Coprime 33 → counts a.val=wheelStage33.count a.val (10^9) := SourceBucketTable33Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density33*fixedSlope (divisorRep i.val) ∧
    density33*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density33 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable33Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density33*fixedSlope (divisorRep i.val) ∧
    density33*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable33Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 1 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 1 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 1 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 1 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 1 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 2 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 2 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 2 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 2 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 2 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 4 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 4 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 4 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 4 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 4 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds5Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 5 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 5 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 5 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds5 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 5 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 5 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds5Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds7Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 7 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 7 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 7 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds7 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 7 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 7 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds7Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 8 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 8 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 8 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 8 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 8 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds10Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 10 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 10 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 10 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds10 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 10 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 10 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds10Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds13Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 13 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 13 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 13 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds13 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 13 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 13 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds13Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds14Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 14 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 14 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 14 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds14 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 14 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 14 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds14Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds16Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 16 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 16 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 16 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds16 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 16 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 16 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds17Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 17 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 17 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 17 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds17 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 17 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 17 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds17Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds19Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 19 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 19 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 19 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds19 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 19 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 19 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds19Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds20Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 20 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 20 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 20 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds20 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 20 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 20 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds20Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds23Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 23 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 23 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 23 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds23 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 23 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 23 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds23Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds25Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 25 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 25 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 25 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds25 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 25 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 25 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds25Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds26Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 26 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 26 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 26 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds26 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 26 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 26 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds26Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds28Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 28 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 28 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 28 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds28 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 28 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 28 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds28Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds29Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 29 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 29 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 29 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds29 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 29 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 29 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds29Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds31Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 31 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 31 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 31 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds31 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 31 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 31 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds31Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable33Details.bounds32Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 32 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 32 (divisorRep i.val) counts density33 ≤ offsetHigh i.val) :=
  ⟨checkOffset 33 32 counts density33 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable33Details.bounds32 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 33 32 (divisorRep i.val) counts density33 ∧
    storedOffset true 33 32 (divisorRep i.val) counts density33 ≤ offsetHigh i.val := SourceBucketTable33Details.bounds32Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 33) (hc : a.Coprime 33) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density33*fixedSlope b ∧ density33*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 33 a b wheelStage33.count density33 ∧
    fixedOffset true 33 a b wheelStage33.count density33 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 33, r.val.Coprime 33 → offsetLow i.val ≤ storedOffset false 33 r.val (divisorRep i.val) counts density33 ∧
      storedOffset true 33 r.val (divisorRep i.val) counts density33 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 33) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 3 33) h)
    · exact bounds4 i
    · exact bounds5 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 6 33) h)
    · exact bounds7 i
    · exact bounds8 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 9 33) h)
    · exact bounds10 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 11 33) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 12 33) h)
    · exact bounds13 i
    · exact bounds14 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 15 33) h)
    · exact bounds16 i
    · exact bounds17 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 18 33) h)
    · exact bounds19 i
    · exact bounds20 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 21 33) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 22 33) h)
    · exact bounds23 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 24 33) h)
    · exact bounds25 i
    · exact bounds26 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 27 33) h)
    · exact bounds28 i
    · exact bounds29 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 30 33) h)
    · exact bounds31 i
    · exact bounds32 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 33 a (divisorRep i.val) counts density33=fixedOffset u 33 a b wheelStage33.count density33 := by
    rw [← storedOffset_rep u 33 a b counts density33 hb]
    exact storedOffset_eq u density33 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket33

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis7Certificate : PLift (∀ i j : Fin 8, expression 7 i.val j.val = coefficient 7 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis7 : ∀ i j : Fin 8, expression 7 i.val j.val = coefficient 7 i.val j.val := basis7Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic15
end

section
namespace Goldbach.SmallCompositeAP

def discrepancyPrimes33 : List ℕ := [2, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41]
def discrepancyOffset33 := progressionOffset 9219704955370 7264009964837

noncomputable def discrepancyCheck33 (a p : ℕ) :=
  bandPageOk 33 a (discrepancyOffset33 a) 12 31531991040 131710070791 47 p discrepancyPrimes33 wheelStage33.count

def DiscrepancyRange33 (first n : ℕ) : Prop :=
  ∀ a : Fin 33, a.val.Coprime 33 → ∀ i : Fin n, discrepancyCheck33 a.val (first+i.val)=true

theorem discrepancyRange33_join {first l r : ℕ}
    (left : DiscrepancyRange33 first l) (right : DiscrepancyRange33 (first+l) r) :
    DiscrepancyRange33 first (l+r) := by
  intro a ha i
  by_cases h : i.val < l
  · exact left a ha ⟨i.val,h⟩
  · have u := i.isLt
    simpa only [show first+l+(i.val-l)=first+i.val by omega] using right a ha ⟨i.val-l,by omega⟩

theorem discrepancy_prefix33 {limit pages : ℕ} (cover : limit ≤ (33*64)*(pages*2^12))
    (checks : DiscrepancyRange33 0 pages) : RankBand 33 limit wheelStage33.count density33 63 := by
  have shift : ∀ a : Fin 33, 33*(discrepancyOffset33 a.val+1) ≡ a.val [MOD discrepancyPrimes33.prod] := by
    decide +kernel
  exact rankBand_of_pages (ps:=discrepancyPrimes33) (off:=discrepancyOffset33) (k:=12) (pages:=pages)
    (num:=31531991040) (den:=131710070791) (err:=47) wheelStage33.correct (by decide) (by decide)
    (fun a ha => shift ⟨a,ha⟩) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover
    (fun a ha hc p hp => by simpa only [Nat.zero_add,discrepancyCheck33] using checks ⟨a,ha⟩ hc ⟨p,hp⟩)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages124Details
end SourceFineAtomPages124Details
open SourceFineAtomPages124Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 12070368)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12070368)) edges0.val (fineLast 6 12070368))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.band0 := storeFineBlock 6 12070368 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 12086752)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12086752)) edges1.val (fineLast 6 12086752))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.band1 := storeFineBlock 6 12086752 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 12103136)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12103136)) edges2.val (fineLast 6 12103136))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.band2 := storeFineBlock 6 12103136 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 12119520)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12119520)) edges3.val (fineLast 6 12119520))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.band3 := storeFineBlock 6 12119520 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages124Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P124 : AtomPage9 124 := finePage9 124 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P124 : GridPage atomGrid15 124 := finePage15 124 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages13Details
end SourceFineAtomPages13Details
open SourceFineAtomPages13Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 4795872)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4795872)) edges0.val (fineLast 6 4795872))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.band0 := storeFineBlock 6 4795872 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 4812256)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4812256)) edges1.val (fineLast 6 4812256))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.band1 := storeFineBlock 6 4812256 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 4828640)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4828640)) edges2.val (fineLast 6 4828640))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.band2 := storeFineBlock 6 4828640 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 4845024)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4845024)) edges3.val (fineLast 6 4845024))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.band3 := storeFineBlock 6 4845024 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages13Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P13 : AtomPage9 13 := finePage9 13 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P13 : GridPage atomGrid15 13 := finePage15 13 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages136Details
end SourceFineAtomPages136Details
open SourceFineAtomPages136Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 12856800)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12856800)) edges0.val (fineLast 6 12856800))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.band0 := storeFineBlock 6 12856800 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 12873184)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12873184)) edges1.val (fineLast 6 12873184))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.band1 := storeFineBlock 6 12873184 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 12889568)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12889568)) edges2.val (fineLast 6 12889568))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.band2 := storeFineBlock 6 12889568 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 12905952)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12905952)) edges3.val (fineLast 6 12905952))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.band3 := storeFineBlock 6 12905952 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages136Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P136 : AtomPage9 136 := finePage9 136 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P136 : GridPage atomGrid15 136 := finePage15 136 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages269Details
end SourceFineAtomPages269Details
open SourceFineAtomPages269Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges0 := savedNatural (fineEdgePacket micro1048576 3 21573088)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags0 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21573088)) edges0.val (fineLast 3 21573088))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band0 := storeFineBlock 3 21573088 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges1 := savedNatural (fineEdgePacket micro1048576 3 21575136)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags1 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21575136)) edges1.val (fineLast 3 21575136))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band1 := storeFineBlock 3 21575136 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges2 := savedNatural (fineEdgePacket micro1048576 3 21577184)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags2 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21577184)) edges2.val (fineLast 3 21577184))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band2 := storeFineBlock 3 21577184 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges3 := savedNatural (fineEdgePacket micro1048576 3 21579232)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags3 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21579232)) edges3.val (fineLast 3 21579232))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band3 := storeFineBlock 3 21579232 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges4 := savedNatural (fineEdgePacket micro1048576 3 21581280)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags4 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21581280)) edges4.val (fineLast 3 21581280))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band4 := storeFineBlock 3 21581280 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges5 := savedNatural (fineEdgePacket micro1048576 3 21583328)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags5 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21583328)) edges5.val (fineLast 3 21583328))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band5 := storeFineBlock 3 21583328 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges6 := savedNatural (fineEdgePacket micro1048576 3 21585376)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags6 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21585376)) edges6.val (fineLast 3 21585376))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band6 := storeFineBlock 3 21585376 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges7 := savedNatural (fineEdgePacket micro1048576 3 21587424)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags7 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21587424)) edges7.val (fineLast 3 21587424))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band7 := storeFineBlock 3 21587424 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K7 := storedFineWords 15 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges8 := savedNatural (fineEdgePacket micro1048576 3 21589472)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags8 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21589472)) edges8.val (fineLast 3 21589472))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band8 := storeFineBlock 3 21589472 edges8 flags8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K8 := storedFineWords 9 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K8 := storedFineWords 15 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges9 := savedNatural (fineEdgePacket micro1048576 3 21591520)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags9 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21591520)) edges9.val (fineLast 3 21591520))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band9 := storeFineBlock 3 21591520 edges9 flags9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K9 := storedFineWords 9 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K9 := storedFineWords 15 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges10 := savedNatural (fineEdgePacket micro1048576 3 21593568)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags10 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21593568)) edges10.val (fineLast 3 21593568))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band10 := storeFineBlock 3 21593568 edges10 flags10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K10 := storedFineWords 9 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K10 := storedFineWords 15 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges11 := savedNatural (fineEdgePacket micro1048576 3 21595616)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags11 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21595616)) edges11.val (fineLast 3 21595616))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band11 := storeFineBlock 3 21595616 edges11 flags11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K11 := storedFineWords 9 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K11 := storedFineWords 15 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges12 := savedNatural (fineEdgePacket micro1048576 3 21597664)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags12 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21597664)) edges12.val (fineLast 3 21597664))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band12 := storeFineBlock 3 21597664 edges12 flags12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K12 := storedFineWords 9 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K12 := storedFineWords 15 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges13 := savedNatural (fineEdgePacket micro1048576 3 21599712)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags13 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21599712)) edges13.val (fineLast 3 21599712))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band13 := storeFineBlock 3 21599712 edges13 flags13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K13 := storedFineWords 9 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K13 := storedFineWords 15 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges14 := savedNatural (fineEdgePacket micro1048576 3 21601760)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags14 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21601760)) edges14.val (fineLast 3 21601760))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band14 := storeFineBlock 3 21601760 edges14 flags14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K14 := storedFineWords 9 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K14 := storedFineWords 15 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges15 := savedNatural (fineEdgePacket micro1048576 3 21603808)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags15 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21603808)) edges15.val (fineLast 3 21603808))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band15 := storeFineBlock 3 21603808 edges15 flags15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K15 := storedFineWords 9 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K15 := storedFineWords 15 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges16 := savedNatural (fineEdgePacket micro1048576 3 21605856)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags16 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21605856)) edges16.val (fineLast 3 21605856))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band16 := storeFineBlock 3 21605856 edges16 flags16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K16 := storedFineWords 9 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K16 := storedFineWords 15 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges17 := savedNatural (fineEdgePacket micro1048576 3 21607904)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags17 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21607904)) edges17.val (fineLast 3 21607904))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band17 := storeFineBlock 3 21607904 edges17 flags17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K17 := storedFineWords 9 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K17 := storedFineWords 15 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges18 := savedNatural (fineEdgePacket micro1048576 3 21609952)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags18 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21609952)) edges18.val (fineLast 3 21609952))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band18 := storeFineBlock 3 21609952 edges18 flags18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K18 := storedFineWords 9 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K18 := storedFineWords 15 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges19 := savedNatural (fineEdgePacket micro1048576 3 21612000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags19 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21612000)) edges19.val (fineLast 3 21612000))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band19 := storeFineBlock 3 21612000 edges19 flags19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K19 := storedFineWords 9 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K19 := storedFineWords 15 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges20 := savedNatural (fineEdgePacket micro1048576 3 21614048)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags20 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21614048)) edges20.val (fineLast 3 21614048))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band20 := storeFineBlock 3 21614048 edges20 flags20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K20 := storedFineWords 9 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K20 := storedFineWords 15 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges21 := savedNatural (fineEdgePacket micro1048576 3 21616096)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags21 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21616096)) edges21.val (fineLast 3 21616096))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band21 := storeFineBlock 3 21616096 edges21 flags21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K21 := storedFineWords 9 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K21 := storedFineWords 15 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges22 := savedNatural (fineEdgePacket micro1048576 3 21618144)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags22 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21618144)) edges22.val (fineLast 3 21618144))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band22 := storeFineBlock 3 21618144 edges22 flags22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K22 := storedFineWords 9 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K22 := storedFineWords 15 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges23 := savedNatural (fineEdgePacket micro1048576 3 21620192)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags23 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21620192)) edges23.val (fineLast 3 21620192))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band23 := storeFineBlock 3 21620192 edges23 flags23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K23 := storedFineWords 9 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K23 := storedFineWords 15 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges24 := savedNatural (fineEdgePacket micro1048576 3 21622240)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags24 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21622240)) edges24.val (fineLast 3 21622240))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band24 := storeFineBlock 3 21622240 edges24 flags24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K24 := storedFineWords 9 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K24 := storedFineWords 15 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges25 := savedNatural (fineEdgePacket micro1048576 3 21624288)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags25 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21624288)) edges25.val (fineLast 3 21624288))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band25 := storeFineBlock 3 21624288 edges25 flags25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K25 := storedFineWords 9 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K25 := storedFineWords 15 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges26 := savedNatural (fineEdgePacket micro1048576 3 21626336)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags26 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21626336)) edges26.val (fineLast 3 21626336))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band26 := storeFineBlock 3 21626336 edges26 flags26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K26 := storedFineWords 9 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K26 := storedFineWords 15 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges27 := savedNatural (fineEdgePacket micro1048576 3 21628384)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags27 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21628384)) edges27.val (fineLast 3 21628384))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band27 := storeFineBlock 3 21628384 edges27 flags27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K27 := storedFineWords 9 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K27 := storedFineWords 15 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges28 := savedNatural (fineEdgePacket micro1048576 3 21630432)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags28 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21630432)) edges28.val (fineLast 3 21630432))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band28 := storeFineBlock 3 21630432 edges28 flags28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K28 := storedFineWords 9 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K28 := storedFineWords 15 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges29 := savedNatural (fineEdgePacket micro1048576 3 21632480)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags29 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21632480)) edges29.val (fineLast 3 21632480))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band29 := storeFineBlock 3 21632480 edges29 flags29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K29 := storedFineWords 9 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K29 := storedFineWords 15 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges30 := savedNatural (fineEdgePacket micro1048576 3 21634528)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags30 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21634528)) edges30.val (fineLast 3 21634528))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band30 := storeFineBlock 3 21634528 edges30 flags30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K30 := storedFineWords 9 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K30 := storedFineWords 15 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.edges31 := savedNatural (fineEdgePacket micro1048576 3 21636576)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.flags31 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21636576)) edges31.val (fineLast 3 21636576))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.band31 := storeFineBlock 3 21636576 edges31 flags31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words9K31 := storedFineWords 9 band31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages269Details.words15K31 := storedFineWords 15 band31

noncomputable def fineVerified9P269 : AtomPage9 269 := finePage9 269 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K16 words9K17) (joinFineWords words9K18 words9K19)) (joinFineWords (joinFineWords words9K20 words9K21) (joinFineWords words9K22 words9K23))) (joinFineWords (joinFineWords (joinFineWords words9K24 words9K25) (joinFineWords words9K26 words9K27)) (joinFineWords (joinFineWords words9K28 words9K29) (joinFineWords words9K30 words9K31)))))

noncomputable def fineVerified15P269 : GridPage atomGrid15 269 := finePage15 269 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K16 words15K17) (joinFineWords words15K18 words15K19)) (joinFineWords (joinFineWords words15K20 words15K21) (joinFineWords words15K22 words15K23))) (joinFineWords (joinFineWords (joinFineWords words15K24 words15K25) (joinFineWords words15K26 words15K27)) (joinFineWords (joinFineWords words15K28 words15K29) (joinFineWords words15K30 words15K31)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages86Details
end SourceFineAtomPages86Details
open SourceFineAtomPages86Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 9580000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9580000)) edges0.val (fineLast 6 9580000))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.band0 := storeFineBlock 6 9580000 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 9596384)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9596384)) edges1.val (fineLast 6 9596384))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.band1 := storeFineBlock 6 9596384 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 9612768)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9612768)) edges2.val (fineLast 6 9612768))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.band2 := storeFineBlock 6 9612768 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 9629152)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9629152)) edges3.val (fineLast 6 9629152))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.band3 := storeFineBlock 6 9629152 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages86Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P86 : AtomPage9 86 := finePage9 86 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P86 : GridPage atomGrid15 86 := finePage15 86 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem profile293930 : Bounds 293930 82944 1347904 1430848 :=
  test_sound (ps:=[2, 5, 7, 13, 17, 19]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

def prefixStage293930 : CountStage 2 293930 := by
  let first : CountStage 2 2 := ⟨rank0 2,initial (by decide)⟩
  let at5 := first.sift 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at7 := at5.sift 7 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at13 := at7.sift 13 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at17 := at13.sift 17 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at19 := at17.sift 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact at19

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def residueMap33 : ResidueTable 33 :=
  ⟨20,0x201f1d1c1a1917141311100e0d0a080705040201,0x1312ff1110ff0f0eff0dffff0c0bff0a09ff0807ffff06ff0504ff0302ff0100ff,0xa0e0c0b1106100f120104030d02080705091301000a04030e0c0d0b110208060705100f09131202010008060a0407030e05100c0f090d0b131211030b0f0011070a05120d06010e090c0213040810040c0605000302120a0b0809011110130e0d070f050201100c00080f060a090d040b13070312110e06030b010e0f000911070c020a1304051208100d070d10110908120005040f0e13010b0a0203060c08040c090106051100031013020e0d120a070f0b0905020d0401100b0c0013070803120f06110e0a0a0e11060f1203080713000c0b1001040d0205090b0f070a120d0e021310030011050601090c04080c0603020a0b01130e0f04050012080911100d070d1008120504130a020c071109000f0e010b03060e11120307130b040d090a060f08000c100102050f070d0e1310110109080b0a1202030005060c0410080413020c090e01060d12050a0711000f0b031112130b0d090f0c10050e0307040a06080001021213090f100507060802110b0d0c0e03040a00011309050708020d030401120f1006110b0c0e0a00,by decide,by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def residueMap33_validCertificate : PLift (residueMap33.Valid) :=
  ⟨by
  apply residueMap33.valid_of_checked
  unfold ResidueTable.Checked
  decide +kernel⟩

theorem residueMap33_valid : residueMap33.Valid := residueMap33_validCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceRankWalk33Details
end SourceRankWalk33Details
open SourceRankWalk33Details

set_option maxRecDepth 50000 in
private noncomputable def SourceRankWalk33Details.shift33Certificate : PLift (∀ a : Fin 33, 33*(discrepancyOffset33 a.val+1) ≡ a.val [MOD discrepancyPrimes33.prod]) :=
  ⟨by decide +kernel⟩

private theorem SourceRankWalk33Details.shift33 : ∀ a : Fin 33, 33*(discrepancyOffset33 a.val+1) ≡ a.val [MOD discrepancyPrimes33.prod] := SourceRankWalk33Details.shift33Certificate.down

noncomputable def walkCheck33 (start size : ℕ) :=
  checkPages (fun a => if a.Coprime 33 then
    rankRecipe.walk (discrepancyOffset33 a) 31531991040 131710070791 47 discrepancyPrimes33 size start (wheelStage33.count a (33*(262144*start))) else true) 0 33

theorem rangeOfWalk33 {start size : ℕ} (ok : walkCheck33 start size=true) : DiscrepancyRange33 start size := by
  intro a ha i
  have checks := checkPages_sound ok a
  simp only [Nat.zero_add,ite_eq_left ha] at checks
  exact rankRecipe.walk_sound wheelStage33.correct (by decide) a.isLt ha (by decide) (shift33 a) (by decide) size start checks i

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density33Certificate : PLift (ErrorBound 33 LogShort.wheel (955514880/131710070791) (378807008/1616615)) :=
  ⟨by
  have origin : ShiftLimits 33 293930 82944 1347904 1430848 71026314 8907 (prefixStage293930.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage293930 profile293930 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density33 : ErrorBound 33 LogShort.wheel (955514880/131710070791) (378807008/1616615) := wheel_density33Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid33 := referenceWith (r:=25) residueMap33 residueMap33_valid (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At1056Certificate : PLift (DiscrepancyRange33 1056 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At1056 : DiscrepancyRange33 1056 32 := rankRun33At1056Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At160Certificate : PLift (DiscrepancyRange33 160 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At160 : DiscrepancyRange33 160 32 := rankRun33At160Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def rankRun33At512Certificate : PLift (DiscrepancyRange33 512 32) :=
  ⟨rangeOfWalk33 (by decide +kernel)⟩

theorem rankRun33At512 : DiscrepancyRange33 512 32 := rankRun33At512Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceUniformTable33Details
end SourceUniformTable33Details
open SourceUniformTable33Details

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceUniformTable33Details.uniformBounds33 : UniformTable 33 wheelStage33.count density33 235 :=
  UniformTable.ofBounds Bucket33.coefficient Bucket33.offsetLow Bucket33.offsetHigh
    Bucket33.lookup (by decide +kernel) (by decide +kernel)

def uniformTable33 : UniformTable 33 wheelStage33.count density33 235 where
  slope := rawSlope Bucket33.coefficient
  low k := ⌊Bucket33.offsetLow k⌋
  high k := ⌈Bucket33.offsetHigh k⌉
  lookup := uniformBounds33.lookup
  leading := uniformBounds33.leading

theorem uniform_density33 : Density.ErrorBound 33 LogShort.wheel (density33:ℝ) ((378807008/1616615:ℚ):ℝ) := by
  convert wheel_density33 using 2 <;> norm_num [density33]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T512 : AtomSource grid33 6 512 :=
  storeProjection grid33 CommonBands.hb1024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T576 : AtomSource grid33 6 576 :=
  storeProjection grid33 CommonBands.hb1152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T640 : AtomSource grid33 6 640 :=
  storeProjection grid33 CommonBands.hb1280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T704 : AtomSource grid33 6 704 :=
  storeProjection grid33 CommonBands.hb1408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T768 : AtomSource grid33 6 768 :=
  storeProjection grid33 CommonBands.hb1536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T832 : AtomSource grid33 6 832 :=
  storeProjection grid33 CommonBands.hb1664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T896 : AtomSource grid33 6 896 :=
  storeProjection grid33 CommonBands.hb1792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T960 : AtomSource grid33 6 960 :=
  storeProjection grid33 CommonBands.hb1920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T7680 : AtomSource grid33 6 7680 :=
  storeProjection grid33 CommonBands.hb15360k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T7744 : AtomSource grid33 6 7744 :=
  storeProjection grid33 CommonBands.hb15488k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7744 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T7808 : AtomSource grid33 6 7808 :=
  storeProjection grid33 CommonBands.hb15616k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T7872 : AtomSource grid33 6 7872 :=
  storeProjection grid33 CommonBands.hb15744k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T7936 : AtomSource grid33 6 7936 :=
  storeProjection grid33 CommonBands.hb15872k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8000 : AtomSource grid33 6 8000 :=
  storeProjection grid33 CommonBands.hb16000k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8000 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8064 : AtomSource grid33 6 8064 :=
  storeProjection grid33 CommonBands.hb16128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8128 : AtomSource grid33 6 8128 :=
  storeProjection grid33 CommonBands.hb16256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8128 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8704 : AtomSource grid33 6 8704 :=
  storeProjection grid33 CommonBands.hb17408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8768 : AtomSource grid33 6 8768 :=
  storeProjection grid33 CommonBands.hb17536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8832 : AtomSource grid33 6 8832 :=
  storeProjection grid33 CommonBands.hb17664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8896 : AtomSource grid33 6 8896 :=
  storeProjection grid33 CommonBands.hb17792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T8960 : AtomSource grid33 6 8960 :=
  storeProjection grid33 CommonBands.hb17920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8960 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9024 : AtomSource grid33 6 9024 :=
  storeProjection grid33 CommonBands.hb18048k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9088 : AtomSource grid33 6 9088 :=
  storeProjection grid33 CommonBands.hb18176k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9088 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9152 : AtomSource grid33 6 9152 :=
  storeProjection grid33 CommonBands.hb18304k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9152 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9216 : AtomSource grid33 6 9216 :=
  storeProjection grid33 CommonBands.hb18432k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9280 : AtomSource grid33 6 9280 :=
  storeProjection grid33 CommonBands.hb18560k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9344 : AtomSource grid33 6 9344 :=
  storeProjection grid33 CommonBands.hb18688k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9408 : AtomSource grid33 6 9408 :=
  storeProjection grid33 CommonBands.hb18816k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9408 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9472 : AtomSource grid33 6 9472 :=
  storeProjection grid33 CommonBands.hb18944k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9472 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9536 : AtomSource grid33 6 9536 :=
  storeProjection grid33 CommonBands.hb19072k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9536 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9600 : AtomSource grid33 6 9600 :=
  storeProjection grid33 CommonBands.hb19200k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9600 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9664 : AtomSource grid33 6 9664 :=
  storeProjection grid33 CommonBands.hb19328k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9664 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10240 : AtomSource grid33 6 10240 :=
  storeProjection grid33 CommonBands.hb20480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10304 : AtomSource grid33 6 10304 :=
  storeProjection grid33 CommonBands.hb20608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10368 : AtomSource grid33 6 10368 :=
  storeProjection grid33 CommonBands.hb20736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10432 : AtomSource grid33 6 10432 :=
  storeProjection grid33 CommonBands.hb20864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10496 : AtomSource grid33 6 10496 :=
  storeProjection grid33 CommonBands.hb20992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10560 : AtomSource grid33 6 10560 :=
  storeProjection grid33 CommonBands.hb21120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10624 : AtomSource grid33 6 10624 :=
  storeProjection grid33 CommonBands.hb21248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10688 : AtomSource grid33 6 10688 :=
  storeProjection grid33 CommonBands.hb21376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10688 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13312 : AtomSource grid33 6 13312 :=
  storeProjection grid33 CommonBands.hb26624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13376 : AtomSource grid33 6 13376 :=
  storeProjection grid33 CommonBands.hb26752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13440 : AtomSource grid33 6 13440 :=
  storeProjection grid33 CommonBands.hb26880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13504 : AtomSource grid33 6 13504 :=
  storeProjection grid33 CommonBands.hb27008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13568 : AtomSource grid33 6 13568 :=
  storeProjection grid33 CommonBands.hb27136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13568 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13632 : AtomSource grid33 6 13632 :=
  storeProjection grid33 CommonBands.hb27264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13696 : AtomSource grid33 6 13696 :=
  storeProjection grid33 CommonBands.hb27392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13760 : AtomSource grid33 6 13760 :=
  storeProjection grid33 CommonBands.hb27520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13760 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13824 : AtomSource grid33 6 13824 :=
  storeProjection grid33 CommonBands.hb27648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13888 : AtomSource grid33 6 13888 :=
  storeProjection grid33 CommonBands.hb27776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T13952 : AtomSource grid33 6 13952 :=
  storeProjection grid33 CommonBands.hb27904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14016 : AtomSource grid33 6 14016 :=
  storeProjection grid33 CommonBands.hb28032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14080 : AtomSource grid33 6 14080 :=
  storeProjection grid33 CommonBands.hb28160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14080 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14144 : AtomSource grid33 6 14144 :=
  storeProjection grid33 CommonBands.hb28288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14208 : AtomSource grid33 6 14208 :=
  storeProjection grid33 CommonBands.hb28416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14272 : AtomSource grid33 6 14272 :=
  storeProjection grid33 CommonBands.hb28544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14272 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14336 : AtomSource grid33 6 14336 :=
  storeProjection grid33 CommonBands.hb28672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14400 : AtomSource grid33 6 14400 :=
  storeProjection grid33 CommonBands.hb28800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14464 : AtomSource grid33 6 14464 :=
  storeProjection grid33 CommonBands.hb28928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14528 : AtomSource grid33 6 14528 :=
  storeProjection grid33 CommonBands.hb29056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14592 : AtomSource grid33 6 14592 :=
  storeProjection grid33 CommonBands.hb29184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14656 : AtomSource grid33 6 14656 :=
  storeProjection grid33 CommonBands.hb29312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14720 : AtomSource grid33 6 14720 :=
  storeProjection grid33 CommonBands.hb29440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T14784 : AtomSource grid33 6 14784 :=
  storeProjection grid33 CommonBands.hb29568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14784 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16592 : AtomSource grid33 4 16592 :=
  storeProjection grid33 CommonBands.hb33184k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16608 : AtomSource grid33 4 16608 :=
  storeProjection grid33 CommonBands.hb33216k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16624 : AtomSource grid33 4 16624 :=
  storeProjection grid33 CommonBands.hb33248k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16640 : AtomSource grid33 4 16640 :=
  storeProjection grid33 CommonBands.hb33280k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16656 : AtomSource grid33 4 16656 :=
  storeProjection grid33 CommonBands.hb33312k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16672 : AtomSource grid33 4 16672 :=
  storeProjection grid33 CommonBands.hb33344k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16688 : AtomSource grid33 4 16688 :=
  storeProjection grid33 CommonBands.hb33376k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16688 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16704 : AtomSource grid33 4 16704 :=
  storeProjection grid33 CommonBands.hb33408k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16704 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16976 : AtomSource grid33 4 16976 :=
  storeProjection grid33 CommonBands.hb33952k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16992 : AtomSource grid33 4 16992 :=
  storeProjection grid33 CommonBands.hb33984k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17008 : AtomSource grid33 4 17008 :=
  storeProjection grid33 CommonBands.hb34016k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17024 : AtomSource grid33 4 17024 :=
  storeProjection grid33 CommonBands.hb34048k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17040 : AtomSource grid33 4 17040 :=
  storeProjection grid33 CommonBands.hb34080k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17056 : AtomSource grid33 4 17056 :=
  storeProjection grid33 CommonBands.hb34112k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17056 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17072 : AtomSource grid33 4 17072 :=
  storeProjection grid33 CommonBands.hb34144k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17088 : AtomSource grid33 4 17088 :=
  storeProjection grid33 CommonBands.hb34176k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17088 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17104 : AtomSource grid33 3 17104 :=
  storeProjection grid33 CommonBands.hb34208k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17112 : AtomSource grid33 3 17112 :=
  storeProjection grid33 CommonBands.hb34224k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17120 : AtomSource grid33 3 17120 :=
  storeProjection grid33 CommonBands.hb34240k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17128 : AtomSource grid33 3 17128 :=
  storeProjection grid33 CommonBands.hb34256k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17136 : AtomSource grid33 3 17136 :=
  storeProjection grid33 CommonBands.hb34272k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17144 : AtomSource grid33 3 17144 :=
  storeProjection grid33 CommonBands.hb34288k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17152 : AtomSource grid33 3 17152 :=
  storeProjection grid33 CommonBands.hb34304k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17152 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17160 : AtomSource grid33 3 17160 :=
  storeProjection grid33 CommonBands.hb34320k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17160 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17168 : AtomSource grid33 3 17168 :=
  storeProjection grid33 CommonBands.hb34336k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17176 : AtomSource grid33 3 17176 :=
  storeProjection grid33 CommonBands.hb34352k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17184 : AtomSource grid33 3 17184 :=
  storeProjection grid33 CommonBands.hb34368k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17192 : AtomSource grid33 3 17192 :=
  storeProjection grid33 CommonBands.hb34384k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17200 : AtomSource grid33 3 17200 :=
  storeProjection grid33 CommonBands.hb34400k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17208 : AtomSource grid33 3 17208 :=
  storeProjection grid33 CommonBands.hb34416k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17216 : AtomSource grid33 3 17216 :=
  storeProjection grid33 CommonBands.hb34432k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17224 : AtomSource grid33 3 17224 :=
  storeProjection grid33 CommonBands.hb34448k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17232 : AtomSource grid33 3 17232 :=
  storeProjection grid33 CommonBands.hb34464k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17240 : AtomSource grid33 3 17240 :=
  storeProjection grid33 CommonBands.hb34480k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17248 : AtomSource grid33 3 17248 :=
  storeProjection grid33 CommonBands.hb34496k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17256 : AtomSource grid33 3 17256 :=
  storeProjection grid33 CommonBands.hb34512k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17264 : AtomSource grid33 3 17264 :=
  storeProjection grid33 CommonBands.hb34528k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17272 : AtomSource grid33 3 17272 :=
  storeProjection grid33 CommonBands.hb34544k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17280 : AtomSource grid33 3 17280 :=
  storeProjection grid33 CommonBands.hb34560k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17288 : AtomSource grid33 3 17288 :=
  storeProjection grid33 CommonBands.hb34576k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17288 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17360 : AtomSource grid33 3 17360 :=
  storeProjection grid33 CommonBands.hb34720k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T17368 : AtomSource grid33 1 17368 :=
  storeProjection grid33 CommonBands.hb34736k2 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17368 i)

end Goldbach.SmallCompositeAP.SortedRows
end

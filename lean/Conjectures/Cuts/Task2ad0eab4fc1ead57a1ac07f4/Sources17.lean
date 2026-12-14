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
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources103
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources15
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16

section
namespace Goldbach.SmallCompositeAP

abbrev density51 : ℚ := 44144787456000/(304250263527210*32)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P2S0G5 : TargetPiece 96 (edgeSequence bandLayout1048576 2 0) 81920 16384 :=
  (compactConsecutiveSlice bandLayout1048576 2 0 81920 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1641
    | 1 => savedPage _ _ _ fourValue1048576D12J1642
    | 2 => savedPage _ _ _ fourValue1048576D12J1643
    | 3 => savedPage _ _ _ fourValue1048576D12J1644
    | 4 => savedPage _ _ _ fourValue1048576D12J1645
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def residueMap51 : ResidueTable 51 :=
  ⟨32,0x32312f2e2c2b2928262523201f1d1c1a1917161413100e0d0b0a080705040201,0x1f1eff1d1cff1b1aff1918ff1716ff15ffff1413ff1211ff100fff0e0dff0c0bffff0aff0908ff0706ff0504ff0302ff0100ff,0x1008190d141c0902070a1a0e040c1e01131b110515181d16030b1206170f1f010010131b081911050d14151c09181d020716030a0b121a0e0617040c0f1f1e02010007161013030a1b080b1911121a050d0e06141704151c0c0f09181f1e1d031109000504100b0c02120708151e1906010a17180d1d13140f1b1a1f160e1c04121814000c0a1d1110061c051e17160908011a03190f0e0215131f0b070d1b0502010d0e00070614161017130304150a1b1c0c080f090b19181f11121e1d1a060311010a0900171805040d100b1d130c02140f121b1a07081f16151e0e1c190713191a171c1d001b0b0e091e100a120d150f01161114041f02030805060c1808140a0e130516120019021e1b18030f101c0704011d061f0d091a0c11150b17090412080118141a03000c190a1d0f0e1110021506131f1c050b071e170d1b160a05021b1c010d0c080e000f0706090b14161918101f111713121e03041d1a150b151a09061d04070f031e0012130e0817110c0d1f011c10181b021916050a140c0603021411010f120a091b00171a071805081f0416150d101e0e0b1d1c19130d0713150f191a0116171c111d0014041b0b1f020e0308091e0506100a0c18120e161b0f1d0d170a191e070c0b0500031c1f1a141318010615081202100409110f170b031815111b1e0c1a02090d19001f0612161d051301040e0a071c1408101008141c070a0e040113051d1612061f00190d09021a0c1e1b111518030b170f110904100212081506011813141a1f1c0300050b0c071e190a170d1d0f1b160e12180c0a1006051e0908030e021f0b1b0414001d111c1716011a190f1513070d13191c1d0b0e1e100d1516041f080518071a17001b090a120f0111140203060c140a051619021b18101c011f0d0c1117080e1312001e030f07041d06091a150b151a1d04031e121317111f10181916140b0906070f000e080c0d011c1b02050a161b0d171e070b051c1f1306150210110e0f1d0a190c00031a14180108120409170b15110c1a090d1f061d0104071c100f03181b1e021900121605130e0a1408180c06050803021f04141116010f150d120a101e090e0b1b001d1c171a191307191c0e1e15161f08071a1b120f14020c131d0b100d0405181700090a011103061a1d1e12111f18190b090f080c1c1b0a15040313171016140607000e0d0102051b0d070b1f1315020e0f19031a01080916171e051c0610111d0a0c00141812041c0e161f1a1b0f14131d0d18170a0106191e15080712020c0b100405000911031d1e1f18090f0c1c15041714060e0d051a1211190b081b0a03131016070001021e1f0f0c0417060e1a120b0a031607021d18091c15140d051119081b131000011f0f1706120b03161d181505111b13011e0c040e1a0a0702091c140d19081000,by decide,by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def residueMap51_validCertificate : PLift (residueMap51.Valid) :=
  ⟨by
  apply residueMap51.valid_of_checked
  unfold ResidueTable.Checked
  decide +kernel⟩

theorem residueMap51_valid : residueMap51.Valid := residueMap51_validCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density51Certificate : PLift (ErrorBound 51 LogShort.wheel (597196800/131710070791) (70108736/323323)) :=
  ⟨by
  have origin : ShiftLimits 51 190190 51840 778230 830070 65726940 137981 (prefixStage190190.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage190190 profile190190 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density51 : ErrorBound 51 LogShort.wheel (597196800/131710070791) (70108736/323323) := wheel_density51Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket51

namespace SourceBucketTable51Details
end SourceBucketTable51Details
open SourceBucketTable51Details

private def SourceBucketTable51Details.counts (a : ℕ) := lane 32 a 0x452fad00452fa50000000000452f9400452fa00000000000452f9f00452f960000000000452f9200452fa40000000000452f9900452fa00000000000452fae000000000000000000452fa800452fb30000000000452fa200452fa90000000000452fa100452f9b0000000000452fa700452f930000000000452f9a00452fa6000000000000000000452f940000000000452f9a00452fa60000000000452f9a00452f980000000000452fa300452fa20000000000452fb500452fab0000000000452f9500452fa000000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0x7c84479000007cd0944d00007d1d574e00007d6aba3b00007db896d300007e06ee9600007e55994e00007ea56bdf00007ef5bfe900007f46971100007f97c69200007fe9a90c0000803c6fa10000808ff04b000080e3cf3c00008139924d0000818fb8d2000081e611690000823cced100008294f474000082ed832b0000834646c90000839f74f7000083fa201a00008455e33a000084b1df2a0000850e4d8c0000856af593000085c8c21500008626c9f4000086863c42000086e6e50a000087494dfb000087ac39f700008810302a00008874ad95000088d9f888000089405aaf000089a74ab400008a0f126e00008a77b56c00008ae1827600008b4ccd8400008bb9520900008c27689600008c96c93d00008d07269700008d782ee900008deb448c00008e5eb39900008ed3322d00008f48c55100008fbf13b200009035c093000090ae4eec000091293393000091a47e340000922096ca0000929de9660000931c7c4c0000939b7b630000941bc36d0000949d5b230000952131d1000095a66b250000962c1c5a000096b33a4e0000973bccdc000097c6de95000098537b26000098e4ee9b00009976f0ff00009a0c649c00009aa3a09a00009b3c12f000009bd7012500009c73351e00009d1204f200009db4e97700009e59364000009efe398300009fa4ae840000a04e1ac50000a0f9d2760000a1a71ab20000a256c99f0000a307493f0000a3bbfa1e0000a47187c90000a52b85d30000a5e939c60000a6a8d7070000a76c65180000a833036b0000a8fbba620000a9c7abe10000aa96f2f00000ab6ad8760000ac4258010000ad1c4fd70000adf7894a0000aed944100000afbf16550000b0af0ef60000b1a218ab0000b296b27d0000b38e7c2e0000b4921cd50000b59eea0e0000b6ada10e0000b7c040d20000b8d8f5200000b9f3bfb50000bb14fde10000bc3cfcc10000bd6c0efb0000bea7b48d0000bfe5fe520000c12c7a550000c278aa420000c3c7c76f0000c51ce76d0000c6856df10000c803b1f50000c985d7790000cb0ffdc50000cc9e44a10000ce428c940000cfeb86ac0000d1a33df90000d36ac19b0000d53d72e00000d721fa000000d919c1d60000db184cc70000dd3b92870000df66d58e0000e1ab87220000e40282d70000e6a3b4630000e95d9a3f0000ec248b950000ef0718ee0000f1f846390000f50882950000f85f3d2d0000fbf3c1670000ffb6ad8a000103c8be9e000107f82a5100010c678d2a000111469d690001164ff3a000011beb40480001223dc7bf00012926dec9000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x40042e4c039d40042719ba2d40041fe7dc12400418b68cc940041185ab6340040a5535b24004032509c34003fbf5df0d4003f4c7233c4003ed98d9124003e66ad9fa4003df3d735c4003d810cbee4003d0e4c1154003c9b903f44003c28ed2804003bb64f0e34003b43b36414003ad11cc544003a5e9806340039ec186f340039799b54a4003907234744003894bda044003822654ce40037b00fa0e400373dbf71c40036cb71dc2400365931e1b40035e6f48bf4003574c7cc34003502a916040034909e36a400341e9909a40033ac9f87f400333aabc4040032c8c0c084003256e197040031e50888b4003173385e740031017161e400308fb6a6b400301e0b76d4002fac6cd504002f3ade0684002ec95c3e04002e57e423e4002de6729ad4002d7514e2b4002d03baae34002c926a8544002c21248f24002bafe57b84002b3ea9bdd4002acd7f7234002a5c6a95940029eb59324400297a4efca40029094fbe240028985b7ec40028276aee440027b6857a44002745ab3df40026d4e423c4002664288ae40025f370c014002582c4d84400251224c9540024a198940400243118b4640023c0be4b94002350681b840022e02bae2400226ffc6b940021ffd5fa8400218fc181c400211fb604a40020afbcf18400203fdfea34001fd00c66f4001f603da2b4001ef07880c4001e80c6f8f4001e112453e4001da18bb294001d32026494001cc27e3b84001c5313dcd4001be3aed614001b74649a04001b053036f4001a9606e7d4001a26f435940019b7f2c5c4001948fcf1c40018da18c9b400186b4687c40017fc8c97a400178de5655400171f4ac3440016b0b67f840016424292340015d3e29174001565b268540014f7905df400148975463400141b6898640013ad8f9f9400133fdd05640012d2326454001264979ef40011f714fe940011899aa9e400111c3932140010aef14e44001041c39924000fd4c2d9e4000f67cb4da4000efaefeb94000e8e27afa4000e21693b94000db4be5d44000d4850d8b4000cdc2420b4000c70028a24000c03f7a0b4000b97f85634000b2c348794000ac07cf8c4000a54eb3e440009e980820400097e30bc340009130a53d40008a80f2fc400083d22d1640007d2832df4000767f3a4e40006fd959c840006935a07a40006299fbc540005c00d6af40005568f72240004ed3bbc04000483fdaca400041aec6bb40003b23a7194000349d5b2a40002e1a79604000279d0fde40002121931140001aaa18de400014391be040000dca6be94000076329aa4000010436c73ffffaab6b37400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x40042e4c1f9f40042719d55140041fe7f698400418b6a6a740041185c41a40040a554f3d40040325229b4003fbf5f8994003f4c73f504003ed98f5bd4003e66af7814003df3d8f354003d810e7c14003d0e4dc944003c9b91ffd4003c28eebf54003bb6506e84003b43b4ba14003ad11e1454003a5e992c640039ec1993a40039799c92e400390724aca4003894bf0ac400382266c3640037b01115b400373dc0ccd40036cb734bc4003659332f040035e6f5ee94003574c92124003502aa48f40034909f6f6400341e9a52940033aca0a4b400333aacf8640032c8c21554003256e301440031e509e8b400317339cd2400310172e35400308fb8326400301e0cdf64002fac6e3514002f3adf64f4002ec95d7f84002e57e55604002de673c7d4002d75162924002d03bbda64002c926bcca4002c2125d164002bafe6c714002b3eab3744002acd810cc4002a5c6c15040029eb5abfe400297a508b540029095122640028985cde940028276c45a40027b686c254002745ac97e40026d4e567b400266429cd240025f3721f04002582c5ff7400251225dde40024a199e2040024311a05c40023c0bfaf84002350697a640022e02d2f1400226ffdf3440021ffd7810400218fc2ef0400211fb76cc40020afbe3b6400203fe13fd4001fd00dc6a4001f603f0774001ef079fea4001e80c88954001e1125e794001da18d6474001d32040ab4001cc27fc534001c53159054001be3b08e84001b74664f34001b0531f974001a9608c6b4001a26f5fb740019b7f470e4001948fe73440018da1a129400186b47c3540017fc8de69400178de699d400171f4c0b940016b0b7df140016424405a40015d3e3f7f4001565b3c3540014f791a6d400148976b85400141b6a07340013ad91048400133fde65540012d233a9f400126498bb540011f715fd640011899b8b5400111c3a28b40010aef23e44001041c461c4000fd4c3b144000f67cc2ed4000efaf0d174000e8e28a104000e216a1b04000db4bf52c4000d4851bc84000cdc24dbc4000c70034ae4000c03f87d14000b97f926c4000b2c354b24000ac07dc614000a54ebf0440009e98139d400097e3156a40009130b08d40008a80fde4400083d2360940007d283eb44000767f45f640006fd967cf40006935add14000629a086a40005c00e26640005569048540004ed3c8424000483fe8bb400041aed37740003b23b2bf4000349d663940002e1a85374000279d19d4400021219ae040001aaa1ed440001439224940000dca7363400007632e42400001043b763ffffaab6e0d400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.counts_at_baseCertificate : PLift (∀ a : Fin 51, a.val.Coprime 51 → counts a.val=wheelStage51.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable51Details.counts_at_base : ∀ a : Fin 51, a.val.Coprime 51 → counts a.val=wheelStage51.count a.val (10^9) := SourceBucketTable51Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density51*fixedSlope (divisorRep i.val) ∧
    density51*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density51 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable51Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density51*fixedSlope (divisorRep i.val) ∧
    density51*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable51Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 1 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 1 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 1 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 1 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 1 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 2 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 2 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 2 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 2 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 2 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 4 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 4 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 4 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 4 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 4 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds5Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 5 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 5 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 5 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds5 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 5 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 5 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds5Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds7Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 7 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 7 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 7 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds7 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 7 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 7 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds7Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 8 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 8 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 8 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 8 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 8 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds10Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 10 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 10 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 10 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds10 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 10 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 10 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds10Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds11Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 11 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 11 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 11 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds11 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 11 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 11 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds13Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 13 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 13 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 13 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds13 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 13 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 13 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds13Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds14Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 14 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 14 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 14 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds14 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 14 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 14 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds14Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds16Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 16 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 16 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 16 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds16 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 16 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 16 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds19Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 19 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 19 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 19 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds19 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 19 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 19 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds19Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds20Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 20 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 20 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 20 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds20 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 20 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 20 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds20Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds22Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 22 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 22 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 22 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds22 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 22 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 22 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds22Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds23Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 23 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 23 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 23 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds23 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 23 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 23 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds23Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds25Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 25 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 25 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 25 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds25 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 25 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 25 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds25Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds26Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 26 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 26 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 26 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds26 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 26 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 26 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds26Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds28Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 28 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 28 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 28 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds28 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 28 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 28 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds28Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds29Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 29 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 29 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 29 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds29 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 29 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 29 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds29Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds31Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 31 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 31 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 31 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds31 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 31 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 31 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds31Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds32Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 32 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 32 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 32 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds32 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 32 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 32 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds32Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds35Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 35 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 35 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 35 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds35 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 35 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 35 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds35Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds37Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 37 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 37 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 37 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds37 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 37 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 37 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds37Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds38Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 38 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 38 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 38 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds38 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 38 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 38 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds38Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds40Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 40 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 40 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 40 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds40 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 40 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 40 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds40Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds41Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 41 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 41 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 41 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds41 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 41 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 41 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds41Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds43Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 43 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 43 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 43 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds43 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 43 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 43 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds43Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds44Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 44 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 44 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 44 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds44 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 44 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 44 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds44Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds46Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 46 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 46 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 46 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds46 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 46 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 46 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds46Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds47Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 47 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 47 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 47 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds47 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 47 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 47 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds47Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds49Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 49 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 49 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 49 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds49 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 49 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 49 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds49Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable51Details.bounds50Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 50 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 50 (divisorRep i.val) counts density51 ≤ offsetHigh i.val) :=
  ⟨checkOffset 51 50 counts density51 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable51Details.bounds50 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 51 50 (divisorRep i.val) counts density51 ∧
    storedOffset true 51 50 (divisorRep i.val) counts density51 ≤ offsetHigh i.val := SourceBucketTable51Details.bounds50Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 51) (hc : a.Coprime 51) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density51*fixedSlope b ∧ density51*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 51 a b wheelStage51.count density51 ∧
    fixedOffset true 51 a b wheelStage51.count density51 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 51, r.val.Coprime 51 → offsetLow i.val ≤ storedOffset false 51 r.val (divisorRep i.val) counts density51 ∧
      storedOffset true 51 r.val (divisorRep i.val) counts density51 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 51) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 3 51) h)
    · exact bounds4 i
    · exact bounds5 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 6 51) h)
    · exact bounds7 i
    · exact bounds8 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 9 51) h)
    · exact bounds10 i
    · exact bounds11 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 12 51) h)
    · exact bounds13 i
    · exact bounds14 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 15 51) h)
    · exact bounds16 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 17 51) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 18 51) h)
    · exact bounds19 i
    · exact bounds20 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 21 51) h)
    · exact bounds22 i
    · exact bounds23 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 24 51) h)
    · exact bounds25 i
    · exact bounds26 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 27 51) h)
    · exact bounds28 i
    · exact bounds29 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 30 51) h)
    · exact bounds31 i
    · exact bounds32 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 33 51) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 34 51) h)
    · exact bounds35 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 36 51) h)
    · exact bounds37 i
    · exact bounds38 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 39 51) h)
    · exact bounds40 i
    · exact bounds41 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 42 51) h)
    · exact bounds43 i
    · exact bounds44 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 45 51) h)
    · exact bounds46 i
    · exact bounds47 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 48 51) h)
    · exact bounds49 i
    · exact bounds50 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 51 a (divisorRep i.val) counts density51=fixedOffset u 51 a b wheelStage51.count density51 := by
    rw [← storedOffset_rep u 51 a b counts density51 hb]
    exact storedOffset_eq u density51 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket51

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid51 := referenceWith (r:=25) residueMap51 residueMap51_valid (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceUniformTable51Details
end SourceUniformTable51Details
open SourceUniformTable51Details

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceUniformTable51Details.uniformBounds51 : UniformTable 51 wheelStage51.count density51 217 :=
  UniformTable.ofBounds Bucket51.coefficient Bucket51.offsetLow Bucket51.offsetHigh
    Bucket51.lookup (by decide +kernel) (by decide +kernel)

def uniformTable51 : UniformTable 51 wheelStage51.count density51 217 where
  slope := rawSlope Bucket51.coefficient
  low k := ⌊Bucket51.offsetLow k⌋
  high k := ⌈Bucket51.offsetHigh k⌉
  lookup := uniformBounds51.lookup
  leading := uniformBounds51.leading

theorem uniform_density51 : Density.ErrorBound 51 LogShort.wheel (density51:ℝ) ((70108736/323323:ℚ):ℝ) := by
  convert wheel_density51 using 2 <;> norm_num [density51]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T512 : AtomSource grid51 6 512 :=
  storeProjection grid51 CommonBands.hb1024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T576 : AtomSource grid51 6 576 :=
  storeProjection grid51 CommonBands.hb1152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T640 : AtomSource grid51 6 640 :=
  storeProjection grid51 CommonBands.hb1280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T704 : AtomSource grid51 6 704 :=
  storeProjection grid51 CommonBands.hb1408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T768 : AtomSource grid51 6 768 :=
  storeProjection grid51 CommonBands.hb1536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T832 : AtomSource grid51 6 832 :=
  storeProjection grid51 CommonBands.hb1664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T896 : AtomSource grid51 6 896 :=
  storeProjection grid51 CommonBands.hb1792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T960 : AtomSource grid51 6 960 :=
  storeProjection grid51 CommonBands.hb1920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5120 : AtomSource grid51 6 5120 :=
  storeProjection grid51 CommonBands.hb10240k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5184 : AtomSource grid51 6 5184 :=
  storeProjection grid51 CommonBands.hb10368k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5248 : AtomSource grid51 6 5248 :=
  storeProjection grid51 CommonBands.hb10496k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5312 : AtomSource grid51 6 5312 :=
  storeProjection grid51 CommonBands.hb10624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5376 : AtomSource grid51 6 5376 :=
  storeProjection grid51 CommonBands.hb10752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5440 : AtomSource grid51 6 5440 :=
  storeProjection grid51 CommonBands.hb10880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5504 : AtomSource grid51 6 5504 :=
  storeProjection grid51 CommonBands.hb11008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5568 : AtomSource grid51 6 5568 :=
  storeProjection grid51 CommonBands.hb11136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5568 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6144 : AtomSource grid51 6 6144 :=
  storeProjection grid51 CommonBands.hb12288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6208 : AtomSource grid51 6 6208 :=
  storeProjection grid51 CommonBands.hb12416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6272 : AtomSource grid51 6 6272 :=
  storeProjection grid51 CommonBands.hb12544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6336 : AtomSource grid51 6 6336 :=
  storeProjection grid51 CommonBands.hb12672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6400 : AtomSource grid51 6 6400 :=
  storeProjection grid51 CommonBands.hb12800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6464 : AtomSource grid51 6 6464 :=
  storeProjection grid51 CommonBands.hb12928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6528 : AtomSource grid51 6 6528 :=
  storeProjection grid51 CommonBands.hb13056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6592 : AtomSource grid51 6 6592 :=
  storeProjection grid51 CommonBands.hb13184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6592 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6656 : AtomSource grid51 6 6656 :=
  storeProjection grid51 CommonBands.hb13312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6720 : AtomSource grid51 6 6720 :=
  storeProjection grid51 CommonBands.hb13440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6784 : AtomSource grid51 6 6784 :=
  storeProjection grid51 CommonBands.hb13568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6784 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6848 : AtomSource grid51 6 6848 :=
  storeProjection grid51 CommonBands.hb13696k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6912 : AtomSource grid51 6 6912 :=
  storeProjection grid51 CommonBands.hb13824k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6976 : AtomSource grid51 6 6976 :=
  storeProjection grid51 CommonBands.hb13952k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7040 : AtomSource grid51 6 7040 :=
  storeProjection grid51 CommonBands.hb14080k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7104 : AtomSource grid51 6 7104 :=
  storeProjection grid51 CommonBands.hb14208k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7104 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7168 : AtomSource grid51 6 7168 :=
  storeProjection grid51 CommonBands.hb14336k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7232 : AtomSource grid51 6 7232 :=
  storeProjection grid51 CommonBands.hb14464k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7296 : AtomSource grid51 6 7296 :=
  storeProjection grid51 CommonBands.hb14592k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7296 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7360 : AtomSource grid51 6 7360 :=
  storeProjection grid51 CommonBands.hb14720k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7424 : AtomSource grid51 6 7424 :=
  storeProjection grid51 CommonBands.hb14848k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7424 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7488 : AtomSource grid51 6 7488 :=
  storeProjection grid51 CommonBands.hb14976k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7488 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7552 : AtomSource grid51 6 7552 :=
  storeProjection grid51 CommonBands.hb15104k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7552 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T7616 : AtomSource grid51 6 7616 :=
  storeProjection grid51 CommonBands.hb15232k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7616 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8192 : AtomSource grid51 6 8192 :=
  storeProjection grid51 CommonBands.hb16384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8256 : AtomSource grid51 6 8256 :=
  storeProjection grid51 CommonBands.hb16512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8320 : AtomSource grid51 6 8320 :=
  storeProjection grid51 CommonBands.hb16640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8384 : AtomSource grid51 6 8384 :=
  storeProjection grid51 CommonBands.hb16768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8448 : AtomSource grid51 6 8448 :=
  storeProjection grid51 CommonBands.hb16896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8448 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8512 : AtomSource grid51 6 8512 :=
  storeProjection grid51 CommonBands.hb17024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8576 : AtomSource grid51 6 8576 :=
  storeProjection grid51 CommonBands.hb17152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8640 : AtomSource grid51 6 8640 :=
  storeProjection grid51 CommonBands.hb17280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8640 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8704 : AtomSource grid51 6 8704 :=
  storeProjection grid51 CommonBands.hb17408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8768 : AtomSource grid51 6 8768 :=
  storeProjection grid51 CommonBands.hb17536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8832 : AtomSource grid51 6 8832 :=
  storeProjection grid51 CommonBands.hb17664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8896 : AtomSource grid51 6 8896 :=
  storeProjection grid51 CommonBands.hb17792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T8960 : AtomSource grid51 6 8960 :=
  storeProjection grid51 CommonBands.hb17920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8960 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9024 : AtomSource grid51 6 9024 :=
  storeProjection grid51 CommonBands.hb18048k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9088 : AtomSource grid51 6 9088 :=
  storeProjection grid51 CommonBands.hb18176k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9088 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9152 : AtomSource grid51 6 9152 :=
  storeProjection grid51 CommonBands.hb18304k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9152 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9216 : AtomSource grid51 6 9216 :=
  storeProjection grid51 CommonBands.hb18432k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9280 : AtomSource grid51 6 9280 :=
  storeProjection grid51 CommonBands.hb18560k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9344 : AtomSource grid51 6 9344 :=
  storeProjection grid51 CommonBands.hb18688k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9408 : AtomSource grid51 6 9408 :=
  storeProjection grid51 CommonBands.hb18816k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9408 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9472 : AtomSource grid51 6 9472 :=
  storeProjection grid51 CommonBands.hb18944k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9472 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9536 : AtomSource grid51 6 9536 :=
  storeProjection grid51 CommonBands.hb19072k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9536 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9600 : AtomSource grid51 6 9600 :=
  storeProjection grid51 CommonBands.hb19200k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9600 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T9664 : AtomSource grid51 6 9664 :=
  storeProjection grid51 CommonBands.hb19328k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9664 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T10240 : AtomSource grid51 6 10240 :=
  storeProjection grid51 CommonBands.hb20480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T10304 : AtomSource grid51 6 10304 :=
  storeProjection grid51 CommonBands.hb20608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T10368 : AtomSource grid51 6 10368 :=
  storeProjection grid51 CommonBands.hb20736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T10432 : AtomSource grid51 6 10432 :=
  storeProjection grid51 CommonBands.hb20864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T10496 : AtomSource grid51 6 10496 :=
  storeProjection grid51 CommonBands.hb20992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T10560 : AtomSource grid51 6 10560 :=
  storeProjection grid51 CommonBands.hb21120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T10624 : AtomSource grid51 6 10624 :=
  storeProjection grid51 CommonBands.hb21248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T10688 : AtomSource grid51 6 10688 :=
  storeProjection grid51 CommonBands.hb21376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10688 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11264 : AtomSource grid51 6 11264 :=
  storeProjection grid51 CommonBands.hb22528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11328 : AtomSource grid51 6 11328 :=
  storeProjection grid51 CommonBands.hb22656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11392 : AtomSource grid51 6 11392 :=
  storeProjection grid51 CommonBands.hb22784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11456 : AtomSource grid51 6 11456 :=
  storeProjection grid51 CommonBands.hb22912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11520 : AtomSource grid51 6 11520 :=
  storeProjection grid51 CommonBands.hb23040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11520 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11584 : AtomSource grid51 6 11584 :=
  storeProjection grid51 CommonBands.hb23168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11648 : AtomSource grid51 6 11648 :=
  storeProjection grid51 CommonBands.hb23296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11712 : AtomSource grid51 6 11712 :=
  storeProjection grid51 CommonBands.hb23424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11712 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11776 : AtomSource grid51 6 11776 :=
  storeProjection grid51 CommonBands.hb23552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11840 : AtomSource grid51 6 11840 :=
  storeProjection grid51 CommonBands.hb23680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11904 : AtomSource grid51 6 11904 :=
  storeProjection grid51 CommonBands.hb23808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T11968 : AtomSource grid51 6 11968 :=
  storeProjection grid51 CommonBands.hb23936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T12032 : AtomSource grid51 6 12032 :=
  storeProjection grid51 CommonBands.hb24064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T12096 : AtomSource grid51 6 12096 :=
  storeProjection grid51 CommonBands.hb24192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T12160 : AtomSource grid51 6 12160 :=
  storeProjection grid51 CommonBands.hb24320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T12224 : AtomSource grid51 6 12224 :=
  storeProjection grid51 CommonBands.hb24448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13312 : AtomSource grid51 6 13312 :=
  storeProjection grid51 CommonBands.hb26624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13376 : AtomSource grid51 6 13376 :=
  storeProjection grid51 CommonBands.hb26752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13440 : AtomSource grid51 6 13440 :=
  storeProjection grid51 CommonBands.hb26880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13504 : AtomSource grid51 6 13504 :=
  storeProjection grid51 CommonBands.hb27008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13568 : AtomSource grid51 6 13568 :=
  storeProjection grid51 CommonBands.hb27136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13568 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13632 : AtomSource grid51 6 13632 :=
  storeProjection grid51 CommonBands.hb27264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13696 : AtomSource grid51 6 13696 :=
  storeProjection grid51 CommonBands.hb27392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13760 : AtomSource grid51 6 13760 :=
  storeProjection grid51 CommonBands.hb27520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13760 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14336 : AtomSource grid51 6 14336 :=
  storeProjection grid51 CommonBands.hb28672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14400 : AtomSource grid51 6 14400 :=
  storeProjection grid51 CommonBands.hb28800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14464 : AtomSource grid51 6 14464 :=
  storeProjection grid51 CommonBands.hb28928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14528 : AtomSource grid51 6 14528 :=
  storeProjection grid51 CommonBands.hb29056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14592 : AtomSource grid51 6 14592 :=
  storeProjection grid51 CommonBands.hb29184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14656 : AtomSource grid51 6 14656 :=
  storeProjection grid51 CommonBands.hb29312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14720 : AtomSource grid51 6 14720 :=
  storeProjection grid51 CommonBands.hb29440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14784 : AtomSource grid51 6 14784 :=
  storeProjection grid51 CommonBands.hb29568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14784 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14848 : AtomSource grid51 6 14848 :=
  storeProjection grid51 CommonBands.hb29696k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14912 : AtomSource grid51 6 14912 :=
  storeProjection grid51 CommonBands.hb29824k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14976 : AtomSource grid51 6 14976 :=
  storeProjection grid51 CommonBands.hb29952k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15040 : AtomSource grid51 6 15040 :=
  storeProjection grid51 CommonBands.hb30080k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15104 : AtomSource grid51 6 15104 :=
  storeProjection grid51 CommonBands.hb30208k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15168 : AtomSource grid51 6 15168 :=
  storeProjection grid51 CommonBands.hb30336k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15232 : AtomSource grid51 6 15232 :=
  storeProjection grid51 CommonBands.hb30464k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15296 : AtomSource grid51 6 15296 :=
  storeProjection grid51 CommonBands.hb30592k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15296 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15360 : AtomSource grid51 6 15360 :=
  storeProjection grid51 CommonBands.hb30720k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15424 : AtomSource grid51 6 15424 :=
  storeProjection grid51 CommonBands.hb30848k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15424 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15488 : AtomSource grid51 6 15488 :=
  storeProjection grid51 CommonBands.hb30976k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15488 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15552 : AtomSource grid51 6 15552 :=
  storeProjection grid51 CommonBands.hb31104k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15552 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15616 : AtomSource grid51 6 15616 :=
  storeProjection grid51 CommonBands.hb31232k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15616 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15680 : AtomSource grid51 5 15680 :=
  storeProjection grid51 CommonBands.hb31360k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15712 : AtomSource grid51 5 15712 :=
  storeProjection grid51 CommonBands.hb31424k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15712 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15744 : AtomSource grid51 5 15744 :=
  storeProjection grid51 CommonBands.hb31488k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15744 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15776 : AtomSource grid51 5 15776 :=
  storeProjection grid51 CommonBands.hb31552k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15808 : AtomSource grid51 5 15808 :=
  storeProjection grid51 CommonBands.hb31616k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15840 : AtomSource grid51 5 15840 :=
  storeProjection grid51 CommonBands.hb31680k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15872 : AtomSource grid51 5 15872 :=
  storeProjection grid51 CommonBands.hb31744k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15904 : AtomSource grid51 5 15904 :=
  storeProjection grid51 CommonBands.hb31808k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15936 : AtomSource grid51 5 15936 :=
  storeProjection grid51 CommonBands.hb31872k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T15968 : AtomSource grid51 5 15968 :=
  storeProjection grid51 CommonBands.hb31936k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16000 : AtomSource grid51 5 16000 :=
  storeProjection grid51 CommonBands.hb32000k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16000 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16032 : AtomSource grid51 5 16032 :=
  storeProjection grid51 CommonBands.hb32064k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16064 : AtomSource grid51 5 16064 :=
  storeProjection grid51 CommonBands.hb32128k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16096 : AtomSource grid51 5 16096 :=
  storeProjection grid51 CommonBands.hb32192k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16128 : AtomSource grid51 5 16128 :=
  storeProjection grid51 CommonBands.hb32256k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16160 : AtomSource grid51 5 16160 :=
  storeProjection grid51 CommonBands.hb32320k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16192 : AtomSource grid51 5 16192 :=
  storeProjection grid51 CommonBands.hb32384k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16224 : AtomSource grid51 5 16224 :=
  storeProjection grid51 CommonBands.hb32448k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16256 : AtomSource grid51 5 16256 :=
  storeProjection grid51 CommonBands.hb32512k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16256 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16288 : AtomSource grid51 5 16288 :=
  storeProjection grid51 CommonBands.hb32576k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16320 : AtomSource grid51 5 16320 :=
  storeProjection grid51 CommonBands.hb32640k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16352 : AtomSource grid51 5 16352 :=
  storeProjection grid51 CommonBands.hb32704k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16384 : AtomSource grid51 4 16384 :=
  storeProjection grid51 CommonBands.hb32768k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16400 : AtomSource grid51 4 16400 :=
  storeProjection grid51 CommonBands.hb32800k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16416 : AtomSource grid51 4 16416 :=
  storeProjection grid51 CommonBands.hb32832k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16432 : AtomSource grid51 4 16432 :=
  storeProjection grid51 CommonBands.hb32864k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16448 : AtomSource grid51 4 16448 :=
  storeProjection grid51 CommonBands.hb32896k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16448 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16720 : AtomSource grid51 4 16720 :=
  storeProjection grid51 CommonBands.hb33440k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16736 : AtomSource grid51 4 16736 :=
  storeProjection grid51 CommonBands.hb33472k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16736 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16752 : AtomSource grid51 4 16752 :=
  storeProjection grid51 CommonBands.hb33504k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16752 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16768 : AtomSource grid51 4 16768 :=
  storeProjection grid51 CommonBands.hb33536k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16784 : AtomSource grid51 4 16784 :=
  storeProjection grid51 CommonBands.hb33568k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16784 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16800 : AtomSource grid51 4 16800 :=
  storeProjection grid51 CommonBands.hb33600k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16800 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16816 : AtomSource grid51 4 16816 :=
  storeProjection grid51 CommonBands.hb33632k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16816 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16832 : AtomSource grid51 4 16832 :=
  storeProjection grid51 CommonBands.hb33664k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16832 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16976 : AtomSource grid51 4 16976 :=
  storeProjection grid51 CommonBands.hb33952k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T16992 : AtomSource grid51 4 16992 :=
  storeProjection grid51 CommonBands.hb33984k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17008 : AtomSource grid51 4 17008 :=
  storeProjection grid51 CommonBands.hb34016k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17024 : AtomSource grid51 4 17024 :=
  storeProjection grid51 CommonBands.hb34048k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17040 : AtomSource grid51 4 17040 :=
  storeProjection grid51 CommonBands.hb34080k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17056 : AtomSource grid51 4 17056 :=
  storeProjection grid51 CommonBands.hb34112k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17056 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17072 : AtomSource grid51 4 17072 :=
  storeProjection grid51 CommonBands.hb34144k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17088 : AtomSource grid51 4 17088 :=
  storeProjection grid51 CommonBands.hb34176k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17088 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17104 : AtomSource grid51 3 17104 :=
  storeProjection grid51 CommonBands.hb34208k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17112 : AtomSource grid51 3 17112 :=
  storeProjection grid51 CommonBands.hb34224k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17120 : AtomSource grid51 3 17120 :=
  storeProjection grid51 CommonBands.hb34240k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17128 : AtomSource grid51 3 17128 :=
  storeProjection grid51 CommonBands.hb34256k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17136 : AtomSource grid51 3 17136 :=
  storeProjection grid51 CommonBands.hb34272k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17144 : AtomSource grid51 3 17144 :=
  storeProjection grid51 CommonBands.hb34288k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17152 : AtomSource grid51 3 17152 :=
  storeProjection grid51 CommonBands.hb34304k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17152 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17160 : AtomSource grid51 3 17160 :=
  storeProjection grid51 CommonBands.hb34320k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17160 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17168 : AtomSource grid51 3 17168 :=
  storeProjection grid51 CommonBands.hb34336k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17176 : AtomSource grid51 3 17176 :=
  storeProjection grid51 CommonBands.hb34352k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17184 : AtomSource grid51 3 17184 :=
  storeProjection grid51 CommonBands.hb34368k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17192 : AtomSource grid51 3 17192 :=
  storeProjection grid51 CommonBands.hb34384k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17200 : AtomSource grid51 3 17200 :=
  storeProjection grid51 CommonBands.hb34400k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17208 : AtomSource grid51 3 17208 :=
  storeProjection grid51 CommonBands.hb34416k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17216 : AtomSource grid51 3 17216 :=
  storeProjection grid51 CommonBands.hb34432k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17224 : AtomSource grid51 3 17224 :=
  storeProjection grid51 CommonBands.hb34448k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17232 : AtomSource grid51 3 17232 :=
  storeProjection grid51 CommonBands.hb34464k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17240 : AtomSource grid51 3 17240 :=
  storeProjection grid51 CommonBands.hb34480k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17248 : AtomSource grid51 3 17248 :=
  storeProjection grid51 CommonBands.hb34496k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17256 : AtomSource grid51 3 17256 :=
  storeProjection grid51 CommonBands.hb34512k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17264 : AtomSource grid51 3 17264 :=
  storeProjection grid51 CommonBands.hb34528k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17272 : AtomSource grid51 3 17272 :=
  storeProjection grid51 CommonBands.hb34544k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17280 : AtomSource grid51 3 17280 :=
  storeProjection grid51 CommonBands.hb34560k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17288 : AtomSource grid51 3 17288 :=
  storeProjection grid51 CommonBands.hb34576k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17288 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17296 : AtomSource grid51 3 17296 :=
  storeProjection grid51 CommonBands.hb34592k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17296 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17304 : AtomSource grid51 3 17304 :=
  storeProjection grid51 CommonBands.hb34608k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17312 : AtomSource grid51 3 17312 :=
  storeProjection grid51 CommonBands.hb34624k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17320 : AtomSource grid51 3 17320 :=
  storeProjection grid51 CommonBands.hb34640k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17328 : AtomSource grid51 3 17328 :=
  storeProjection grid51 CommonBands.hb34656k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17336 : AtomSource grid51 3 17336 :=
  storeProjection grid51 CommonBands.hb34672k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17344 : AtomSource grid51 3 17344 :=
  storeProjection grid51 CommonBands.hb34688k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T17352 : AtomSource grid51 3 17352 :=
  storeProjection grid51 CommonBands.hb34704k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17352 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def parameters51 : IntegerParameters := ⟨0x40042e4c1fa040042e4c039c843e00007c84479040042719d55240042719ba2c836500007cd0944d40041fe7f69940041fe7dc11828c00007d1d574e400418b6a6a8400418b68cc881b300007d6aba3b40041185c41b40041185ab6280da00007db896d340040a554f3e40040a5535b1800100007e06ee9640040325229c4004032509c27f2800007e55994e4003fbf5f89a4003fbf5df0c7e4f00007ea56bdf4003f4c73f514003f4c7233b7d7600007ef5bfe94003ed98f5be4003ed98d9117c9d00007f4697114003e66af7824003e66ad9f97bc400007f97c6924003df3d8f364003df3d735b7aeb00007fe9a90c4003d810e7c24003d810cbed7a120000803c6fa14003d0e4dc954003d0e4c11479390000808ff04b4003c9b91ffe4003c9b903f37860000080e3cf3c4003c28eebf64003c28ed27f778700008139924d4003bb6506e94003bb64f0e276ae0000818fb8d24003b43b4ba24003b43b364075d5000081e611694003ad11e1464003ad11cc5374fc0000823cced14003a5e992c74003a5e98062742300008294f47440039ec1993b40039ec186f2734a000082ed832b40039799c92f40039799b54972710000834646c9400390724acb40039072347371980000839f74f74003894bf0ad4003894bda0370bf000083fa201a400382266c374003822654cd6fe600008455e33a40037b01115c40037b00fa0d6f0d000084b1df2a400373dc0cce400373dbf71b6e340000850e4d8c40036cb734bd40036cb71dc16d5b0000856af5934003659332f1400365931e1a6c82000085c8c21540035e6f5eea40035e6f48be6ba900008626c9f44003574c92134003574c7cc26ad0000086863c424003502aa4904003502a915f69f7000086e6e50a40034909f6f740034909e369691e000087494dfb400341e9a52a400341e990996845000087ac39f740033aca0a4c40033ac9f87e676c00008810302a400333aacf87400333aabc3f669300008874ad9540032c8c215640032c8c0c0765ba000088d9f8884003256e30154003256e196f64e1000089405aaf40031e509e8c40031e50888a6408000089a74ab4400317339cd34003173385e6632f00008a0f126e400310172e3640031017161d625600008a77b56c400308fb8327400308fb6a6a617d00008ae18276400301e0cdf7400301e0b76c60a400008b4ccd844002fac6e3524002fac6cd4f5fcb00008bb952094002f3adf6504002f3ade0675ef200008c2768964002ec95d7f94002ec95c3df5e1900008c96c93d4002e57e55614002e57e423d5d4000008d0726974002de673c7e4002de6729ac5c6700008d782ee94002d75162934002d7514e2a5b8e00008deb448c4002d03bbda74002d03baae25ab500008e5eb3994002c926bccb4002c926a85359dc00008ed3322d4002c2125d174002c21248f1590300008f48c5514002bafe6c724002bafe57b7582a00008fbf13b24002b3eab3754002b3ea9bdc575100009035c0934002acd810cd4002acd7f7225678000090ae4eec4002a5c6c1514002a5c6a958559f00009129339340029eb5abff40029eb5932354c6000091a47e34400297a508b6400297a4efc953ed0000922096ca40029095122740029094fbe153140000929de96640028985cdea40028985b7eb523b0000931c7c4c40028276c45b40028276aee351620000939b7b6340027b686c2640027b6857a350890000941bc36d4002745ac97f4002745ab3de4fb00000949d5b2340026d4e567c40026d4e423b4ed70000952131d1400266429cd34002664288ad4dfe000095a66b2540025f3721f140025f370c004d250000962c1c5a4002582c5ff84002582c4d834c4c000096b33a4e400251225ddf400251224c944b730000973bccdc40024a199e2140024a19893f4a9a000097c6de9540024311a05d400243118b4549c1000098537b2640023c0bfaf940023c0be4b848e8000098e4ee9b4002350697a74002350681b7480f00009976f0ff40022e02d2f240022e02bae1473600009a0c649c400226ffdf35400226ffc6b8465d00009aa3a09a40021ffd781140021ffd5fa7458400009b3c12f0400218fc2ef1400218fc181b44ab00009bd70125400211fb76cd400211fb604943d200009c73351e40020afbe3b740020afbcf1742f900009d1204f2400203fe13fe400203fdfea2422000009db4e9774001fd00dc6b4001fd00c66e414700009e5936404001f603f0784001f603da2a406e00009efe39834001ef079feb4001ef07880b3f9500009fa4ae844001e80c88964001e80c6f8e3ebc0000a04e1ac54001e1125e7a4001e112453d3de30000a0f9d2764001da18d6484001da18bb283d0a0000a1a71ab24001d32040ac4001d32026483c310000a256c99f4001cc27fc544001cc27e3b73b580000a307493f4001c53159064001c5313dcc3a7f0000a3bbfa1e4001be3b08e94001be3aed6039a60000a47187c94001b74664f44001b746499f38cd0000a52b85d34001b0531f984001b053036e37f40000a5e939c64001a9608c6c4001a9606e7c371b0000a6a8d7074001a26f5fb84001a26f435836420000a76c651840019b7f470f40019b7f2c5b35690000a833036b4001948fe7354001948fcf1b34900000a8fbba6240018da1a12a40018da18c9a33b70000a9c7abe1400186b47c36400186b4687b32de0000aa96f2f040017fc8de6a40017fc8c97932050000ab6ad876400178de699e400178de5654312c0000ac425801400171f4c0ba400171f4ac3330530000ad1c4fd740016b0b7df240016b0b67f72f7a0000adf7894a40016424405b4001642429222ea10000aed9441040015d3e3f8040015d3e29162dc80000afbf16554001565b3c364001565b26842cef0000b0af0ef640014f791a6e40014f7905de2c160000b1a218ab400148976b864001489754622b3d0000b296b27d400141b6a074400141b689852a640000b38e7c2e40013ad9104940013ad8f9f8298b0000b4921cd5400133fde656400133fdd05528b20000b59eea0e40012d233aa040012d23264427d90000b6ada10e400126498bb64001264979ee27000000b7c040d240011f715fd740011f714fe826270000b8d8f52040011899b8b640011899aa9d254e0000b9f3bfb5400111c3a28c400111c3932024750000bb14fde140010aef23e540010aef14e3239c0000bc3cfcc14001041c461d4001041c399122c30000bd6c0efb4000fd4c3b154000fd4c2d9d21ea0000bea7b48d4000f67cc2ee4000f67cb4d921110000bfe5fe524000efaf0d184000efaefeb820380000c12c7a554000e8e28a114000e8e27af91f5f0000c278aa424000e216a1b14000e21693b81e860000c3c7c76f4000db4bf52d4000db4be5d31dad0000c51ce76d4000d4851bc94000d4850d8a1cd40000c6856df14000cdc24dbd4000cdc2420a1bfb0000c803b1f54000c70034af4000c70028a11b220000c985d7794000c03f87d24000c03f7a0a1a490000cb0ffdc54000b97f926d4000b97f856219700000cc9e44a14000b2c354b34000b2c3487818970000ce428c944000ac07dc624000ac07cf8b17be0000cfeb86ac4000a54ebf054000a54eb3e316e50000d1a33df940009e98139e40009e98081f160c0000d36ac19b400097e3156b400097e30bc215330000d53d72e040009130b08e40009130a53c145a0000d721fa0040008a80fde540008a80f2fb13810000d919c1d6400083d2360a400083d22d1512a80000db184cc740007d283eb540007d2832de11cf0000dd3b92874000767f45f74000767f3a4d10f60000df66d58e40006fd967d040006fd959c7101d0000e1ab872240006935add240006935a0790f440000e40282d74000629a086b40006299fbc40e6b0000e6a3b46340005c00e26740005c00d6ae0d920000e95d9a3f40005569048640005568f7210cb90000ec248b9540004ed3c84340004ed3bbbf0be00000ef0718ee4000483fe8bc4000483fdac90b070000f1f84639400041aed378400041aec6ba0a2e0000f508829540003b23b2c040003b23a71809550000f85f3d2d4000349d663a4000349d5b29087c0000fbf3c16740002e1a853840002e1a795f07a30000ffb6ad8a4000279d19d54000279d0fdd06ca000103c8be9e400021219ae140002121931005f1000107f82a5140001aaa1ed540001aaa18dd051800010c678d2a40001439224a400014391bdf043f000111469d6940000dca736440000dca6be803660001164ff3a0400007632e434000076329a9028d00011beb4048400001043b774000010436c601b40001223dc7bf3ffffaab6e0e3ffffaab6b3600da00012926dec94000000000013fffffffffff00da000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def parameters51_correctCertificate : PLift (parameters51.Agrees uniformTable51.slope uniformTable51.budget uniformTable51.offset) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem parameters51_correct : parameters51.Agrees uniformTable51.slope uniformTable51.budget uniformTable51.offset := parameters51_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec51 : RegionSpec 262144 where
  layout := bandLayout262144
  width := 104
  phi := 32
  error := 217
  parameters := parameters51
  slope := uniformTable51.slope
  budget := uniformTable51.budget
  offset := uniformTable51.offset
  agrees := parameters51_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry51P0S2 : regionSpec51.fullGeometry 0 2 :=
  geo262144_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry51P1S0 : regionSpec51.fullGeometry 1 0 :=
  geo262144_1_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry51P2S2 : regionSpec51.fullGeometry 2 2 :=
  geo262144_2_2

end Goldbach.SmallCompositeAP
end

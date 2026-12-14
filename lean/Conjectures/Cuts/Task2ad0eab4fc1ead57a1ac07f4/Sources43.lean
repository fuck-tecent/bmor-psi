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
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources102
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources107
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources115
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket21

namespace SourceBucketTable21Details
end SourceBucketTable21Details
open SourceBucketTable21Details

private def SourceBucketTable21Details.counts (a : ℕ) := lane 32 a 0xb87f0100b87eff0000000000b87efe00b87f09000000000000000000b87f070000000000b87f0100b87eff0000000000b87efd000000000000000000b87f0f00b87efc0000000000b87efa00b87f0400000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0x14c0b698000014cd6e0cf00014da3937b00014e71f09f00014f419234000150127c3a000150e4437c000151b91faa0001528f551800015366e82e0001543f66db00015519c2cd000155f67f03000156d52b74000157b4d34c0001589986230001597f423200015a6583c400015b4cd22f00015c37e13600015d24087200015e10bcc500015efe8d3f00015ff0559c000160e5089c000161da531a000162d0cecc000163c7e434000164c2058e000165bcc535000166bb4b5c000167bd0d71000168c37a9e000169cb453d00016ad5d5c600016be1cee500016cefec1700016e00f1d400016f1371e20001702831260001713f3921000172595be600017377796100017498dac3000175be6c3b000176e76df9000178131194000179407d1800017a73617700017ba7344400017cdddb2300017e17638200017f52df310001808f56dd000181d0d27700018318898900018461508c000185ac3cc6000186fa6e650001884bf6210001899e9e5e00018af4b3ce00018c4e485e00018dadda2f00018f111dba00019075a0f2000191ddf0d10001934a224b000194bcfc3900019633f312000197b7d19e0001993d2d5500019acbb6f700019c5f019a00019df587d700019f92adb80001a13338500001a2dab7dc0001a48d193f0001a6433b560001a7fb44080001a9b726b50001ab7af20e0001ad44dbe50001af12f1db0001b0e76efd0001b2be18a80001b49ff0510001b68414c30001b8740f8a0001ba6def660001bc6ce8150001be7662eb0001c088091f0001c29f465a0001c4bf1fae0001c6e7dd2c0001c91cebe70001cb5b955a0001cda0d4ea0001cfe96e1c0001d243602c0001d4a83b8e0001d72827e50001d9b041c90001dc3c86a50001ded14b260001e185a2380001e45270270001e72458270001ea00acdc0001eced38570001efdf548f0001f2e2a5040001f5f7f7590001f92027f30001fc69e1790001ffbaa631000203214639000206971b5b00020a14be7e00020da2692500021163cfda0002155f2fe300021964e94400021d7ffa0d000221a60c5a00022606cc3700022a7411cd00022f08a544000233c7599f000238a3dd0100023daff002000242ef5a3a00024840ccbf00024df43168000253bce425000259c9685b00026006b23e00026709e10800026e4ef0a9000275b6c98d00027d68427a00028540bb4400028d6c06e3000296534dcd00029fdf59130002a9e7241b0002b4c1fc510002bfeb1b850002cbbecdc70002d8bc4e6d0002e62a89ac0002f51e00c1000305fa14a800031867a76f000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x400b26202478400b12ef60bc400affbfba6d400aec9192ba400ad9648be0400ac638a7f9400ab30d862d400a9fe516cc400a8cbdd11f400a7997b7eb400a667267dc400a534eac68400a402cefcb400a2d0cd135400a19ed806b400a06d24e964009f3b7f13a4009e09dfe924009cd84e3a24009ba6ec0414009a759793940099444a04240098130a42540096e1fb3f040095b10fbc540094802b639400934f5549c400921e8667140090eddbb4f4008fbd384954008e8cc0e9d4008d5c6ee144008c2c51d4d4008afc441aa40089cc553a2400889c75da9400876cae011400863d05d5e400850d6d82340083dded4af40082ae855dd400817f3e1a74008050202364007f2123b294007df251a9d4007cc3a20124007b950c61a4007a66883854007938393954007809f32ea40076dbc823f40075adb8555400747fbac724007351c67c240072240099b40070f67362e4006fc8efa7f4006e9b7f3414006d6e2bc0d4006c40f59814006b13c958f40069e6bad3540068b9ca57d400678d0c85440066606d9354006533d901e400640763a7b40062db0dff540061aeedc5c4006082ee26c4005f57526ff4005e2bc1f414005d00765324005bd54da2c4005aaa3c899400597f5b310400585491e2c4005729f981540055ffac19b40054d57810540053ab50c8640052814341d400515769d2b400502db82524004f04213ab4004ddab2f6a4004cb15259d4004b88370444004a5f29a76400493663b3b400480dd812e40046e569f9d40045bd38023400449533ed6400436d4ec92400424598c88400411e12aef4003ff6cd9da4003ecfba58f4003da8c8ba24003c81e80844003b5b5d95e4003a35083db400390f326e240037e9822b740036c3e4d39400359e6db064003479803b04003354f9622400323087811400310c3fef54002fe838f014002ec447dd84002da0995c74002c7d2efb54002b5a0a3f24002a375da0c4002914c9a4140027f280b0240026d06ac9d40025ae6ed73400248ca75dd400236b831c8400224b0bc3f400212ab244e400200a955094001eea971434001dcb379fd4001cabf8eea4001b8d1ee244001a6eacf1b400195082a3b4001832c713b40017157e8ef40015f85d5ce40014dc094b340013bfdfed240012a43acc94001188f1262400106f005ac4000f5579f434000e3c2a2a24000d234ae274000c0aa58234000af2776cd40009db476ac40008c4e560140007af152f5400069a2e29d4000585992864000471af553400035eda679400024c67ed1400013b32087400002b5ed273ffff1c9213a400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x400b26202f6b400b12ef6bcb400affbfc4f1400aec919d22400ad96496d2400ac638b245400ab30d9217400a9fe52118400a8cbddaf0400a7997c184400a66726f92400a534eb378400a402cf79c400a2d0cd769400a19ed87e8400a06d254e44009f3b7f8bf4009e09e072a4009cd84ecba4009ba6ec9984009a759823640099444a92240098130ab4e40096e1fbcd040095b1104c040094802bd99400934f55c4c400921e86ddc40090eddc1f94008fbd38a214008e8cc153b4008d5c6f4cd4008c2c524054008afc446b840089cc558e7400889c763c8400876cae742400863d06457400850d6e04740083ddedb5540082ae85c67400817f3e7fc40080502099b4007f21242fa4007df2520f04007cc3a26144007b950cc7f4007a6688a97400793839a704007809f39f240076dbc881040075adb8a5f400747fbb28c4007351c6d39400722400edb40070f673b5a4006fc8f013b4006e9b7fa334006d6e2c1d44006c40f60724006b13c9bdd40069e6bb34c40068b9cab0c400678d0ce2340066606df5b4006533d9508400640763f9a40062db0e48b40061aeee1754006082ee80c4005f5752a9e4005e2bc231e4005d00768ca4005bd54dea54005aaa3ce1f400597f5b8bb4005854925974005729f9fb440055ffac8fa40054d57885440053ab5145a400528143c8140051576a692400502db8aad4004f0421a8e4004ddab36324004cb152bdf4004b883769e4004a5f2a27c40049366430b400480dd87c140046e56a5a640045bd386b14004495344c4400436d4f4104004245994bf400411e133404003ff6ce2144003ecfbad794003da8c91754003c81e86dc4003b5b5e1964003a3508c7d400390f32fd440037e982b3f40036c3e55a2400359e6e1c8400347980c184003354f9ea3400323087f06400310c405644002fe83960f4002ec4484ca4002da099d3d4002c7d2f68d4002b5a0ac6e4002a375e2a24002914ca14e40027f28115740026d06b38f40025ae6f44a400248ca7b13400236b83884400224b0c315400212ab299e400200a959d64001eea975ed4001dcb37e424001cabf93964001b8d1f1664001a6ead413400195082eeb4001832c760440017157ed3740015f85d9de40014dc097d940013bfe02f940012a43b0624001188f16ed400106f0099a4000f557a2cf4000e3c2a7424000d234b2ea4000c0aa5c804000af277adf40009db4790d40008c4e596e40007af1559a400069a2e5bd40005859950b4000471af7f1400035eda92a400024c6812f400013b32281400002b5ed773ffff1c922ef400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.counts_at_baseCertificate : PLift (∀ a : Fin 21, a.val.Coprime 21 → counts a.val=wheelStage21.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable21Details.counts_at_base : ∀ a : Fin 21, a.val.Coprime 21 → counts a.val=wheelStage21.count a.val (10^9) := SourceBucketTable21Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density21*fixedSlope (divisorRep i.val) ∧
    density21*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density21 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable21Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density21*fixedSlope (divisorRep i.val) ∧
    density21*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable21Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 1 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 1 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 1 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 1 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 1 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 2 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 2 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 2 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 2 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 2 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 4 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 4 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 4 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 4 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 4 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds5Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 5 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 5 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 5 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds5 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 5 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 5 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds5Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 8 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 8 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 8 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 8 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 8 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds10Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 10 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 10 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 10 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds10 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 10 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 10 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds10Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds11Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 11 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 11 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 11 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds11 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 11 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 11 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds13Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 13 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 13 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 13 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds13 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 13 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 13 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds13Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds16Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 16 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 16 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 16 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds16 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 16 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 16 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds17Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 17 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 17 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 17 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds17 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 17 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 17 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds17Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds19Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 19 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 19 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 19 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds19 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 19 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 19 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds19Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable21Details.bounds20Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 20 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 20 (divisorRep i.val) counts density21 ≤ offsetHigh i.val) :=
  ⟨checkOffset 21 20 counts density21 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable21Details.bounds20 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 21 20 (divisorRep i.val) counts density21 ∧
    storedOffset true 21 20 (divisorRep i.val) counts density21 ≤ offsetHigh i.val := SourceBucketTable21Details.bounds20Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 21) (hc : a.Coprime 21) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density21*fixedSlope b ∧ density21*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 21 a b wheelStage21.count density21 ∧
    fixedOffset true 21 a b wheelStage21.count density21 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 21, r.val.Coprime 21 → offsetLow i.val ≤ storedOffset false 21 r.val (divisorRep i.val) counts density21 ∧
      storedOffset true 21 r.val (divisorRep i.val) counts density21 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 21) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 3 21) h)
    · exact bounds4 i
    · exact bounds5 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 6 21) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 7 21) h)
    · exact bounds8 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 9 21) h)
    · exact bounds10 i
    · exact bounds11 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 12 21) h)
    · exact bounds13 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 14 21) h)
    · exact False.elim ((by decide : ¬ Nat.Coprime 15 21) h)
    · exact bounds16 i
    · exact bounds17 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 18 21) h)
    · exact bounds19 i
    · exact bounds20 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 21 a (divisorRep i.val) counts density21=fixedOffset u 21 a b wheelStage21.count density21 := by
    rw [← storedOffset_rep u 21 a b counts density21 hb]
    exact storedOffset_eq u density21 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket21

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

def evaluateWord : ℕ → ℕ
  | 0 => 0xb6db6db6d
  | 1 => 0x6dd75d76d
  | 2 => 0x75daeb75d
  | 3 => 0xaed6dbb5d
  | 4 => 0xae3b2571d
  | 5 => 0xb1cadd8e5
  | 6 => 0xb55a95aad
  | 7 => 0x763725b1d
  | 8 => 0x72c6ed8e5
  | 9 => 0x6f56b56ad
  | 10 => 0x775b9369d
  | 11 => 0x72cb5b8e5
  | 12 => 0x6e3b23b2d
  | 13 => 0xad57b3a9d
  | 14 => 0xb1c76b8e5
  | 15 => 0xb6372372d
  | _ => 0

def evaluate (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 3 j (evaluateWord i) : ℤ) - 4

def recoverWord : ℕ → ℕ
  | 0 => 0x8e68e66e86e8aaaa
  | 1 => 0xb87b8798598566aa
  | 2 => 0xb29b2992b92baaaa
  | 3 => 0x589b8778b985a66a
  | 4 => 0x82a82a6e86e866aa
  | 5 => 0x5e7b297e592b6a6a
  | 6 => 0x5e75e792b92b66aa
  | 7 => 0x82a8e6a286e86a6a
  | 8 => 0x589589985985aaaa
  | 9 => 0xb295e77e592ba66a
  | 10 => 0xb8758978b9856a6a
  | 11 => 0x8e682aa286e8a66a
  | _ => 0

def recover (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 4 j (recoverWord i) : ℤ) - 8

def expression (c i j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 16, recover c t * (evaluate t i * evaluate t j)

def coefficient (c i j : ℕ) : ℤ :=
  if j = residueMap21.difference c i then 24 else 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9

def evaluateWord : ℕ → ℕ
  | 0 => 0x2db6d
  | 1 => 0x1d75d
  | 2 => 0x2b91d
  | 3 => 0x2c6e5
  | 4 => 0x2d4ad
  | 5 => 0x1dc9d
  | 6 => 0x1cae5
  | 7 => 0x1b92d
  | _ => 0

def evaluate (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 3 j (evaluateWord i) : ℤ) - 4

def recoverWord : ℕ → ℕ
  | 0 => 0x8e66e8aa
  | 1 => 0xb879856a
  | 2 => 0xb2992baa
  | 3 => 0x5e792b6a
  | 4 => 0x589985aa
  | 5 => 0x82a6e86a
  | _ => 0

def recover (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 4 j (recoverWord i) : ℤ) - 8

def expression (c i j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 8, recover c t * (evaluate t i * evaluate t j)

def coefficient (c i j : ℕ) : ℤ :=
  if j = residueMap9.difference c i then 12 else 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem profile646646 : Bounds 646646 207360 3365212 3572572 :=
  test_sound (ps:=[2, 7, 11, 13, 17, 19]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

def prefixStage646646 : CountStage 2 646646 := by
  let first : CountStage 2 2 := ⟨rank0 2,initial (by decide)⟩
  let at7 := first.sift 7 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at11 := at7.sift 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at13 := at11.sift 13 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at17 := at13.sift 17 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at19 := at17.sift 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact at19

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid21 := referenceWith (r:=9) residueMap21 residueMap21_valid (by decide) (by decide)
  (by norm_num [Mesh.seed,seed524288,Edges.scale])

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9728 : AtomSource grid33 6 9728 :=
  storeProjection grid33 CommonBands.hb19456k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9728 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9792 : AtomSource grid33 6 9792 :=
  storeProjection grid33 CommonBands.hb19584k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9792 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9856 : AtomSource grid33 6 9856 :=
  storeProjection grid33 CommonBands.hb19712k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9856 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9920 : AtomSource grid33 6 9920 :=
  storeProjection grid33 CommonBands.hb19840k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9920 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T9984 : AtomSource grid33 6 9984 :=
  storeProjection grid33 CommonBands.hb19968k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9984 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10048 : AtomSource grid33 6 10048 :=
  storeProjection grid33 CommonBands.hb20096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10112 : AtomSource grid33 6 10112 :=
  storeProjection grid33 CommonBands.hb20224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T10176 : AtomSource grid33 6 10176 :=
  storeProjection grid33 CommonBands.hb20352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10176 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11264 : AtomSource grid33 6 11264 :=
  storeProjection grid33 CommonBands.hb22528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11328 : AtomSource grid33 6 11328 :=
  storeProjection grid33 CommonBands.hb22656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11392 : AtomSource grid33 6 11392 :=
  storeProjection grid33 CommonBands.hb22784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11456 : AtomSource grid33 6 11456 :=
  storeProjection grid33 CommonBands.hb22912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11520 : AtomSource grid33 6 11520 :=
  storeProjection grid33 CommonBands.hb23040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11520 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11584 : AtomSource grid33 6 11584 :=
  storeProjection grid33 CommonBands.hb23168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11648 : AtomSource grid33 6 11648 :=
  storeProjection grid33 CommonBands.hb23296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T11712 : AtomSource grid33 6 11712 :=
  storeProjection grid33 CommonBands.hb23424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11712 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12288 : AtomSource grid33 6 12288 :=
  storeProjection grid33 CommonBands.hb24576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12352 : AtomSource grid33 6 12352 :=
  storeProjection grid33 CommonBands.hb24704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12416 : AtomSource grid33 6 12416 :=
  storeProjection grid33 CommonBands.hb24832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12480 : AtomSource grid33 6 12480 :=
  storeProjection grid33 CommonBands.hb24960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12544 : AtomSource grid33 6 12544 :=
  storeProjection grid33 CommonBands.hb25088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12608 : AtomSource grid33 6 12608 :=
  storeProjection grid33 CommonBands.hb25216k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12672 : AtomSource grid33 6 12672 :=
  storeProjection grid33 CommonBands.hb25344k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T12736 : AtomSource grid33 6 12736 :=
  storeProjection grid33 CommonBands.hb25472k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12736 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density9Certificate : PLift (ErrorBound 9 LogShort.wheel (3185049600/131710070791) (78969952/323323)) :=
  ⟨by
  have origin : ShiftLimits 9 3233230 829440 23848670 24678110 222102990 1796239 (prefixStage3233230.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage3233230 profile3233230 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density9 : ErrorBound 9 LogShort.wheel (3185049600/131710070791) (78969952/323323) := wheel_density9Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceUniformTable21Details
end SourceUniformTable21Details
open SourceUniformTable21Details

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceUniformTable21Details.uniformBounds21 : UniformTable 21 wheelStage21.count density21 191 :=
  UniformTable.ofBounds Bucket21.coefficient Bucket21.offsetLow Bucket21.offsetHigh
    Bucket21.lookup (by decide +kernel) (by decide +kernel)

def uniformTable21 : UniformTable 21 wheelStage21.count density21 191 where
  slope := rawSlope Bucket21.coefficient
  low k := ⌊Bucket21.offsetLow k⌋
  high k := ⌈Bucket21.offsetHigh k⌉
  lookup := uniformBounds21.lookup
  leading := uniformBounds21.leading

theorem uniform_density21 : Density.ErrorBound 21 LogShort.wheel (density21:ℝ) ((61726816/323323:ℚ):ℝ) := by
  convert wheel_density21 using 2 <;> norm_num [density21]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis3Certificate : PLift (∀ i j : Fin 12, expression 3 i.val j.val = coefficient 3 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis3 : ∀ i j : Fin 12, expression 3 i.val j.val = coefficient 3 i.val j.val := basis3Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis4Certificate : PLift (∀ i j : Fin 12, expression 4 i.val j.val = coefficient 4 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis4 : ∀ i j : Fin 12, expression 4 i.val j.val = coefficient 4 i.val j.val := basis4Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis5Certificate : PLift (∀ i j : Fin 12, expression 5 i.val j.val = coefficient 5 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis5 : ∀ i j : Fin 12, expression 5 i.val j.val = coefficient 5 i.val j.val := basis5Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis6Certificate : PLift (∀ i j : Fin 12, expression 6 i.val j.val = coefficient 6 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis6 : ∀ i j : Fin 12, expression 6 i.val j.val = coefficient 6 i.val j.val := basis6Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis7Certificate : PLift (∀ i j : Fin 12, expression 7 i.val j.val = coefficient 7 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis7 : ∀ i j : Fin 12, expression 7 i.val j.val = coefficient 7 i.val j.val := basis7Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis0Certificate : PLift (∀ i j : Fin 6, expression 0 i.val j.val = coefficient 0 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis0 : ∀ i j : Fin 6, expression 0 i.val j.val = coefficient 0 i.val j.val := basis0Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis1Certificate : PLift (∀ i j : Fin 6, expression 1 i.val j.val = coefficient 1 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis1 : ∀ i j : Fin 6, expression 1 i.val j.val = coefficient 1 i.val j.val := basis1Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis2Certificate : PLift (∀ i j : Fin 6, expression 2 i.val j.val = coefficient 2 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis2 : ∀ i j : Fin 6, expression 2 i.val j.val = coefficient 2 i.val j.val := basis2Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis3Certificate : PLift (∀ i j : Fin 6, expression 3 i.val j.val = coefficient 3 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis3 : ∀ i j : Fin 6, expression 3 i.val j.val = coefficient 3 i.val j.val := basis3Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis4Certificate : PLift (∀ i j : Fin 6, expression 4 i.val j.val = coefficient 4 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis4 : ∀ i j : Fin 6, expression 4 i.val j.val = coefficient 4 i.val j.val := basis4Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis5Certificate : PLift (∀ i j : Fin 6, expression 5 i.val j.val = coefficient 5 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis5 : ∀ i j : Fin 6, expression 5 i.val j.val = coefficient 5 i.val j.val := basis5Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T1024 : AtomSource grid21 7 1024 :=
  storeProjection grid21 CommonBands.b1024k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T1152 : AtomSource grid21 7 1152 :=
  storeProjection grid21 CommonBands.b1152k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T1280 : AtomSource grid21 7 1280 :=
  storeProjection grid21 CommonBands.b1280k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T1408 : AtomSource grid21 7 1408 :=
  storeProjection grid21 CommonBands.b1408k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T1536 : AtomSource grid21 7 1536 :=
  storeProjection grid21 CommonBands.b1536k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T1664 : AtomSource grid21 7 1664 :=
  storeProjection grid21 CommonBands.b1664k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T1792 : AtomSource grid21 7 1792 :=
  storeProjection grid21 CommonBands.b1792k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T1920 : AtomSource grid21 7 1920 :=
  storeProjection grid21 CommonBands.b1920k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T12288 : AtomSource grid21 7 12288 :=
  storeProjection grid21 CommonBands.b12288k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T12416 : AtomSource grid21 7 12416 :=
  storeProjection grid21 CommonBands.b12416k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T12544 : AtomSource grid21 7 12544 :=
  storeProjection grid21 CommonBands.b12544k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T12672 : AtomSource grid21 7 12672 :=
  storeProjection grid21 CommonBands.b12672k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T12800 : AtomSource grid21 7 12800 :=
  storeProjection grid21 CommonBands.b12800k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T12928 : AtomSource grid21 7 12928 :=
  storeProjection grid21 CommonBands.b12928k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T13056 : AtomSource grid21 7 13056 :=
  storeProjection grid21 CommonBands.b13056k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T13184 : AtomSource grid21 7 13184 :=
  storeProjection grid21 CommonBands.b13184k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T14336 : AtomSource grid21 7 14336 :=
  storeProjection grid21 CommonBands.b14336k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T14464 : AtomSource grid21 7 14464 :=
  storeProjection grid21 CommonBands.b14464k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T14592 : AtomSource grid21 7 14592 :=
  storeProjection grid21 CommonBands.b14592k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T14720 : AtomSource grid21 7 14720 :=
  storeProjection grid21 CommonBands.b14720k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T14848 : AtomSource grid21 7 14848 :=
  storeProjection grid21 CommonBands.b14848k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T14976 : AtomSource grid21 7 14976 :=
  storeProjection grid21 CommonBands.b14976k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T15104 : AtomSource grid21 7 15104 :=
  storeProjection grid21 CommonBands.b15104k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T15232 : AtomSource grid21 7 15232 :=
  storeProjection grid21 CommonBands.b15232k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T16384 : AtomSource grid21 7 16384 :=
  storeProjection grid21 CommonBands.b16384k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T16512 : AtomSource grid21 7 16512 :=
  storeProjection grid21 CommonBands.b16512k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T16640 : AtomSource grid21 7 16640 :=
  storeProjection grid21 CommonBands.b16640k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T16768 : AtomSource grid21 7 16768 :=
  storeProjection grid21 CommonBands.b16768k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T16896 : AtomSource grid21 7 16896 :=
  storeProjection grid21 CommonBands.b16896k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T17024 : AtomSource grid21 7 17024 :=
  storeProjection grid21 CommonBands.b17024k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T17152 : AtomSource grid21 7 17152 :=
  storeProjection grid21 CommonBands.b17152k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T17280 : AtomSource grid21 7 17280 :=
  storeProjection grid21 CommonBands.b17280k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T17408 : AtomSource grid21 7 17408 :=
  storeProjection grid21 CommonBands.b17408k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T17536 : AtomSource grid21 7 17536 :=
  storeProjection grid21 CommonBands.b17536k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T17664 : AtomSource grid21 7 17664 :=
  storeProjection grid21 CommonBands.b17664k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T17792 : AtomSource grid21 7 17792 :=
  storeProjection grid21 CommonBands.b17792k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T17920 : AtomSource grid21 7 17920 :=
  storeProjection grid21 CommonBands.b17920k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T18048 : AtomSource grid21 7 18048 :=
  storeProjection grid21 CommonBands.b18048k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T18176 : AtomSource grid21 7 18176 :=
  storeProjection grid21 CommonBands.b18176k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T18304 : AtomSource grid21 7 18304 :=
  storeProjection grid21 CommonBands.b18304k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T19456 : AtomSource grid21 7 19456 :=
  storeProjection grid21 CommonBands.b19456k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T19584 : AtomSource grid21 7 19584 :=
  storeProjection grid21 CommonBands.b19584k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T19712 : AtomSource grid21 7 19712 :=
  storeProjection grid21 CommonBands.b19712k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T19840 : AtomSource grid21 7 19840 :=
  storeProjection grid21 CommonBands.b19840k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T19968 : AtomSource grid21 7 19968 :=
  storeProjection grid21 CommonBands.b19968k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T20096 : AtomSource grid21 7 20096 :=
  storeProjection grid21 CommonBands.b20096k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T20224 : AtomSource grid21 7 20224 :=
  storeProjection grid21 CommonBands.b20224k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T20352 : AtomSource grid21 7 20352 :=
  storeProjection grid21 CommonBands.b20352k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T26624 : AtomSource grid21 7 26624 :=
  storeProjection grid21 CommonBands.b26624k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T26752 : AtomSource grid21 7 26752 :=
  storeProjection grid21 CommonBands.b26752k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T26880 : AtomSource grid21 7 26880 :=
  storeProjection grid21 CommonBands.b26880k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T27008 : AtomSource grid21 7 27008 :=
  storeProjection grid21 CommonBands.b27008k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T27136 : AtomSource grid21 7 27136 :=
  storeProjection grid21 CommonBands.b27136k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T27264 : AtomSource grid21 7 27264 :=
  storeProjection grid21 CommonBands.b27264k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T27392 : AtomSource grid21 7 27392 :=
  storeProjection grid21 CommonBands.b27392k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T27520 : AtomSource grid21 7 27520 :=
  storeProjection grid21 CommonBands.b27520k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T28672 : AtomSource grid21 7 28672 :=
  storeProjection grid21 CommonBands.b28672k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T28800 : AtomSource grid21 7 28800 :=
  storeProjection grid21 CommonBands.b28800k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T28928 : AtomSource grid21 7 28928 :=
  storeProjection grid21 CommonBands.b28928k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T29056 : AtomSource grid21 7 29056 :=
  storeProjection grid21 CommonBands.b29056k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T29184 : AtomSource grid21 7 29184 :=
  storeProjection grid21 CommonBands.b29184k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T29312 : AtomSource grid21 7 29312 :=
  storeProjection grid21 CommonBands.b29312k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T29440 : AtomSource grid21 7 29440 :=
  storeProjection grid21 CommonBands.b29440k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T29568 : AtomSource grid21 7 29568 :=
  storeProjection grid21 CommonBands.b29568k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T29696 : AtomSource grid21 7 29696 :=
  storeProjection grid21 CommonBands.b29696k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T29824 : AtomSource grid21 7 29824 :=
  storeProjection grid21 CommonBands.b29824k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T29952 : AtomSource grid21 7 29952 :=
  storeProjection grid21 CommonBands.b29952k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T30080 : AtomSource grid21 7 30080 :=
  storeProjection grid21 CommonBands.b30080k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T30208 : AtomSource grid21 7 30208 :=
  storeProjection grid21 CommonBands.b30208k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T30336 : AtomSource grid21 7 30336 :=
  storeProjection grid21 CommonBands.b30336k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T30464 : AtomSource grid21 7 30464 :=
  storeProjection grid21 CommonBands.b30464k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T30592 : AtomSource grid21 7 30592 :=
  storeProjection grid21 CommonBands.b30592k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T3072 : AtomSource grid21 7 3072 :=
  storeProjection grid21 CommonBands.b3072k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T3200 : AtomSource grid21 7 3200 :=
  storeProjection grid21 CommonBands.b3200k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T3328 : AtomSource grid21 7 3328 :=
  storeProjection grid21 CommonBands.b3328k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T3456 : AtomSource grid21 7 3456 :=
  storeProjection grid21 CommonBands.b3456k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T3584 : AtomSource grid21 7 3584 :=
  storeProjection grid21 CommonBands.b3584k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T3712 : AtomSource grid21 7 3712 :=
  storeProjection grid21 CommonBands.b3712k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T3840 : AtomSource grid21 7 3840 :=
  storeProjection grid21 CommonBands.b3840k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T3968 : AtomSource grid21 7 3968 :=
  storeProjection grid21 CommonBands.b3968k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T30720 : AtomSource grid21 7 30720 :=
  storeProjection grid21 CommonBands.b30720k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T30848 : AtomSource grid21 7 30848 :=
  storeProjection grid21 CommonBands.b30848k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T30976 : AtomSource grid21 7 30976 :=
  storeProjection grid21 CommonBands.b30976k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31104 : AtomSource grid21 7 31104 :=
  storeProjection grid21 CommonBands.b31104k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31232 : AtomSource grid21 7 31232 :=
  storeProjection grid21 CommonBands.b31232k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31360 : AtomSource grid21 6 31360 :=
  storeProjection grid21 CommonBands.b31360k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31424 : AtomSource grid21 6 31424 :=
  storeProjection grid21 CommonBands.b31424k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31488 : AtomSource grid21 6 31488 :=
  storeProjection grid21 CommonBands.b31488k6 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31552 : AtomSource grid21 6 31552 :=
  storeProjection grid21 CommonBands.b31552k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31616 : AtomSource grid21 6 31616 :=
  storeProjection grid21 CommonBands.b31616k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31680 : AtomSource grid21 6 31680 :=
  storeProjection grid21 CommonBands.b31680k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31744 : AtomSource grid21 6 31744 :=
  storeProjection grid21 CommonBands.b31744k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31808 : AtomSource grid21 6 31808 :=
  storeProjection grid21 CommonBands.b31808k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31872 : AtomSource grid21 6 31872 :=
  storeProjection grid21 CommonBands.b31872k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T31936 : AtomSource grid21 6 31936 :=
  storeProjection grid21 CommonBands.b31936k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32000 : AtomSource grid21 6 32000 :=
  storeProjection grid21 CommonBands.b32000k6 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32576 : AtomSource grid21 6 32576 :=
  storeProjection grid21 CommonBands.b32576k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32640 : AtomSource grid21 6 32640 :=
  storeProjection grid21 CommonBands.b32640k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32704 : AtomSource grid21 6 32704 :=
  storeProjection grid21 CommonBands.b32704k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32768 : AtomSource grid21 5 32768 :=
  storeProjection grid21 CommonBands.b32768k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32800 : AtomSource grid21 5 32800 :=
  storeProjection grid21 CommonBands.b32800k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32832 : AtomSource grid21 5 32832 :=
  storeProjection grid21 CommonBands.b32832k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32864 : AtomSource grid21 5 32864 :=
  storeProjection grid21 CommonBands.b32864k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32896 : AtomSource grid21 5 32896 :=
  storeProjection grid21 CommonBands.b32896k5 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32928 : AtomSource grid21 5 32928 :=
  storeProjection grid21 CommonBands.b32928k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32960 : AtomSource grid21 5 32960 :=
  storeProjection grid21 CommonBands.b32960k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T32992 : AtomSource grid21 5 32992 :=
  storeProjection grid21 CommonBands.b32992k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33024 : AtomSource grid21 5 33024 :=
  storeProjection grid21 CommonBands.b33024k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33056 : AtomSource grid21 5 33056 :=
  storeProjection grid21 CommonBands.b33056k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33088 : AtomSource grid21 5 33088 :=
  storeProjection grid21 CommonBands.b33088k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33120 : AtomSource grid21 5 33120 :=
  storeProjection grid21 CommonBands.b33120k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33152 : AtomSource grid21 5 33152 :=
  storeProjection grid21 CommonBands.b33152k5 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33184 : AtomSource grid21 5 33184 :=
  storeProjection grid21 CommonBands.b33184k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33216 : AtomSource grid21 5 33216 :=
  storeProjection grid21 CommonBands.b33216k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33248 : AtomSource grid21 5 33248 :=
  storeProjection grid21 CommonBands.b33248k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33280 : AtomSource grid21 5 33280 :=
  storeProjection grid21 CommonBands.b33280k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33312 : AtomSource grid21 5 33312 :=
  storeProjection grid21 CommonBands.b33312k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33344 : AtomSource grid21 5 33344 :=
  storeProjection grid21 CommonBands.b33344k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33376 : AtomSource grid21 5 33376 :=
  storeProjection grid21 CommonBands.b33376k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T33408 : AtomSource grid21 5 33408 :=
  storeProjection grid21 CommonBands.b33408k5 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34464 : AtomSource grid21 4 34464 :=
  storeProjection grid21 CommonBands.b34464k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34480 : AtomSource grid21 4 34480 :=
  storeProjection grid21 CommonBands.b34480k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34496 : AtomSource grid21 4 34496 :=
  storeProjection grid21 CommonBands.b34496k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34512 : AtomSource grid21 4 34512 :=
  storeProjection grid21 CommonBands.b34512k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34528 : AtomSource grid21 4 34528 :=
  storeProjection grid21 CommonBands.b34528k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34544 : AtomSource grid21 4 34544 :=
  storeProjection grid21 CommonBands.b34544k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34560 : AtomSource grid21 4 34560 :=
  storeProjection grid21 CommonBands.b34560k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34576 : AtomSource grid21 4 34576 :=
  storeProjection grid21 CommonBands.b34576k4 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T6144 : AtomSource grid21 7 6144 :=
  storeProjection grid21 CommonBands.b6144k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T6272 : AtomSource grid21 7 6272 :=
  storeProjection grid21 CommonBands.b6272k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T6400 : AtomSource grid21 7 6400 :=
  storeProjection grid21 CommonBands.b6400k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T6528 : AtomSource grid21 7 6528 :=
  storeProjection grid21 CommonBands.b6528k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T6656 : AtomSource grid21 7 6656 :=
  storeProjection grid21 CommonBands.b6656k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T6784 : AtomSource grid21 7 6784 :=
  storeProjection grid21 CommonBands.b6784k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T6912 : AtomSource grid21 7 6912 :=
  storeProjection grid21 CommonBands.b6912k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T7040 : AtomSource grid21 7 7040 :=
  storeProjection grid21 CommonBands.b7040k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T7168 : AtomSource grid21 7 7168 :=
  storeProjection grid21 CommonBands.b7168k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T7296 : AtomSource grid21 7 7296 :=
  storeProjection grid21 CommonBands.b7296k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T7424 : AtomSource grid21 7 7424 :=
  storeProjection grid21 CommonBands.b7424k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T7552 : AtomSource grid21 7 7552 :=
  storeProjection grid21 CommonBands.b7552k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T7680 : AtomSource grid21 7 7680 :=
  storeProjection grid21 CommonBands.b7680k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T7808 : AtomSource grid21 7 7808 :=
  storeProjection grid21 CommonBands.b7808k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T7936 : AtomSource grid21 7 7936 :=
  storeProjection grid21 CommonBands.b7936k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T8064 : AtomSource grid21 7 8064 :=
  storeProjection grid21 CommonBands.b8064k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T8192 : AtomSource grid21 7 8192 :=
  storeProjection grid21 CommonBands.b8192k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T8320 : AtomSource grid21 7 8320 :=
  storeProjection grid21 CommonBands.b8320k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T8448 : AtomSource grid21 7 8448 :=
  storeProjection grid21 CommonBands.b8448k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T8576 : AtomSource grid21 7 8576 :=
  storeProjection grid21 CommonBands.b8576k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T8704 : AtomSource grid21 7 8704 :=
  storeProjection grid21 CommonBands.b8704k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T8832 : AtomSource grid21 7 8832 :=
  storeProjection grid21 CommonBands.b8832k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T8960 : AtomSource grid21 7 8960 :=
  storeProjection grid21 CommonBands.b8960k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T9088 : AtomSource grid21 7 9088 :=
  storeProjection grid21 CommonBands.b9088k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T9216 : AtomSource grid21 7 9216 :=
  storeProjection grid21 CommonBands.b9216k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T9344 : AtomSource grid21 7 9344 :=
  storeProjection grid21 CommonBands.b9344k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T9472 : AtomSource grid21 7 9472 :=
  storeProjection grid21 CommonBands.b9472k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T9600 : AtomSource grid21 7 9600 :=
  storeProjection grid21 CommonBands.b9600k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T9728 : AtomSource grid21 7 9728 :=
  storeProjection grid21 CommonBands.b9728k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T9856 : AtomSource grid21 7 9856 :=
  storeProjection grid21 CommonBands.b9856k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T9984 : AtomSource grid21 7 9984 :=
  storeProjection grid21 CommonBands.b9984k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T10112 : AtomSource grid21 7 10112 :=
  storeProjection grid21 CommonBands.b10112k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def parameters21 : IntegerParameters := ⟨0x400b26202f6c400b26202477746700014c0b6980400b12ef6bcc400b12ef60bb73a800014cd6e0cf400affbfc4f2400affbfba6c72e900014da3937b400aec919d23400aec9192b9722a00014e71f09f400ad96496d3400ad9648bdf716b00014f419234400ac638b246400ac638a7f870ac000150127c3a400ab30d9218400ab30d862c6fed000150e4437c400a9fe52119400a9fe516cb6f2e000151b91faa400a8cbddaf1400a8cbdd11e6e6f0001528f5518400a7997c185400a7997b7ea6db000015366e82e400a66726f93400a667267db6cf10001543f66db400a534eb379400a534eac676c3200015519c2cd400a402cf79d400a402cefca6b73000155f67f03400a2d0cd76a400a2d0cd1346ab4000156d52b74400a19ed87e9400a19ed806a69f5000157b4d34c400a06d254e5400a06d24e9569360001589986234009f3b7f8c04009f3b7f13968770001597f42324009e09e072b4009e09dfe9167b800015a6583c44009cd84ecbb4009cd84e3a166f900015b4cd22f4009ba6ec9994009ba6ec040663a00015c37e1364009a75982374009a7597938657b00015d24087240099444a92340099444a04164bc00015e10bcc540098130ab4f40098130a42463fd00015efe8d3f40096e1fbcd140096e1fb3ef633e00015ff0559c40095b1104c140095b10fbc4627f000160e5089c40094802bd9a40094802b63861c0000161da531a400934f55c4d400934f5549b6101000162d0cecc400921e86ddd400921e866706042000163c7e43440090eddc1fa40090eddbb4e5f83000164c2058e4008fbd38a224008fbd384945ec4000165bcc5354008e8cc153c4008e8cc0e9c5e05000166bb4b5c4008d5c6f4ce4008d5c6ee135d46000167bd0d714008c2c524064008c2c51d4c5c87000168c37a9e4008afc446b94008afc441a95bc8000169cb453d40089cc558e840089cc553a15b0900016ad5d5c6400889c763c9400889c75da85a4a00016be1cee5400876cae743400876cae010598b00016cefec17400863d06458400863d05d5d58cc00016e00f1d4400850d6e048400850d6d822580d00016f1371e240083ddedb5640083dded4ae574e00017028312640082ae85c6840082ae855dc568f0001713f3921400817f3e7fd400817f3e1a655d0000172595be640080502099c40080502023555110001737779614007f21242fb4007f2123b28545200017498dac34007df2520f14007df251a9c5393000175be6c3b4007cc3a26154007cc3a201152d4000176e76df94007b950cc804007b950c61952150001781311944007a6688a984007a66883845156000179407d18400793839a71400793839394509700017a7361774007809f39f34007809f32e94fd800017ba7344440076dbc881140076dbc823e4f1900017cdddb2340075adb8a6040075adb85544e5a00017e176382400747fbb28d400747fbac714d9b00017f52df314007351c6d3a4007351c67c14cdc0001808f56dd400722400edc40072240099a4c1d000181d0d27740070f673b5b40070f67362d4b5e0001831889894006fc8f013c4006fc8efa7e4a9f00018461508c4006e9b7fa344006e9b7f34049e0000185ac3cc64006d6e2c1d54006d6e2bc0c4921000186fa6e654006c40f60734006c40f598048620001884bf6214006b13c9bde4006b13c958e47a30001899e9e5e40069e6bb34d40069e6bad3446e400018af4b3ce40068b9cab0d40068b9ca57c462500018c4e485e400678d0ce24400678d0c853456600018dadda2f40066606df5c40066606d93444a700018f111dba4006533d95094006533d901d43e800019075a0f2400640763f9b400640763a7a4329000191ddf0d140062db0e48c40062db0dff4426a0001934a224b40061aeee17640061aeedc5b41ab000194bcfc394006082ee80d4006082ee26b40ec00019633f3124005f5752a9f4005f57526fe402d000197b7d19e4005e2bc231f4005e2bc1f403f6e0001993d2d554005d00768cb4005d00765313eaf00019acbb6f74005bd54dea64005bd54da2b3def00019c5f019a4005aaa3ce204005aaa3c8983d3000019df587d7400597f5b8bc400597f5b30f3c7100019f92adb8400585492598400585491e2b3bb20001a13338504005729f9fb54005729f98143af30001a2dab7dc40055ffac8fb40055ffac19a3a340001a48d193f40054d57885540054d57810439750001a6433b5640053ab5145b40053ab50c8538b60001a7fb4408400528143c8240052814341c37f70001a9b726b540051576a693400515769d2a37380001ab7af20e400502db8aae400502db825136790001ad44dbe54004f0421a8f4004f04213aa35ba0001af12f1db4004ddab36334004ddab2f6934fb0001b0e76efd4004cb152be04004cb15259c343c0001b2be18a84004b883769f4004b8837043337d0001b49ff0514004a5f2a27d4004a5f29a7532be0001b68414c340049366430c400493663b3a31ff0001b8740f8a400480dd87c2400480dd812d31400001ba6def6640046e56a5a740046e569f9c30810001bc6ce81540045bd386b240045bd380222fc20001be7662eb4004495344c5400449533ed52f030001c088091f400436d4f411400436d4ec912e440001c29f465a4004245994c0400424598c872d850001c4bf1fae400411e13341400411e12aee2cc60001c6e7dd2c4003ff6ce2154003ff6cd9d92c070001c91cebe74003ecfbad7a4003ecfba58e2b480001cb5b955a4003da8c91764003da8c8ba12a890001cda0d4ea4003c81e86dd4003c81e808329ca0001cfe96e1c4003b5b5e1974003b5b5d95d290b0001d243602c4003a3508c7e4003a35083da284c0001d4a83b8e400390f32fd5400390f326e1278d0001d72827e540037e982b4040037e9822b626ce0001d9b041c940036c3e55a340036c3e4d38260f0001dc3c86a5400359e6e1c9400359e6db0525500001ded14b26400347980c194003479803af24910001e185a2384003354f9ea44003354f962123d20001e4527027400323087f0740032308781023130001e7245827400310c40565400310c3fef422540001ea00acdc4002fe8396104002fe838f0021950001eced38574002ec4484cb4002ec447dd720d60001efdf548f4002da099d3e4002da0995c620170001f2e2a5044002c7d2f68e4002c7d2efb41f580001f5f7f7594002b5a0ac6f4002b5a0a3f11e990001f92027f34002a375e2a34002a375da0b1dda0001fc69e1794002914ca14f4002914c9a401d1b0001ffbaa63140027f28115840027f280b011c5c00020321463940026d06b39040026d06ac9c1b9d000206971b5b40025ae6f44b40025ae6ed721ade00020a14be7e400248ca7b14400248ca75dc1a1f00020da26925400236b83885400236b831c7196000021163cfda400224b0c316400224b0bc3e18a10002155f2fe3400212ab299f400212ab244d17e200021964e944400200a959d7400200a95508172300021d7ffa0d4001eea975ee4001eea971421664000221a60c5a4001dcb37e434001dcb379fc15a500022606cc374001cabf93974001cabf8ee914e600022a7411cd4001b8d1f1674001b8d1ee23142700022f08a5444001a6ead4144001a6eacf1a1368000233c7599f400195082eec400195082a3a12a9000238a3dd014001832c76054001832c713a11ea00023daff00240017157ed3840017157e8ee112b000242ef5a3a40015f85d9df40015f85d5cd106c00024840ccbf40014dc097da40014dc094b20fad00024df4316840013bfe02fa40013bfdfed10eee000253bce42540012a43b06340012a43acc80e2f000259c9685b4001188f16ee4001188f12610d7000026006b23e400106f0099b400106f005ab0cb100026709e1084000f557a2d04000f5579f420bf200026e4ef0a94000e3c2a7434000e3c2a2a10b33000275b6c98d4000d234b2eb4000d234ae260a7400027d68427a4000c0aa5c814000c0aa582209b500028540bb444000af277ae04000af2776cc08f600028d6c06e340009db4790e40009db476ab0837000296534dcd40008c4e596f40008c4e5600077800029fdf591340007af1559b40007af152f406b90002a9e7241b400069a2e5be400069a2e29c05fa0002b4c1fc5140005859950c400058599285053b0002bfeb1b854000471af7f24000471af552047c0002cbbecdc7400035eda92b400035eda67803bd0002d8bc4e6d400024c68130400024c67ed002fe0002e62a89ac400013b32282400013b32086023f0002f51e00c1400002b5ed78400002b5ed260180000305fa14a83ffff1c922f03ffff1c9213900c000031867a76f4000000000013fffffffffff00c0000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def parameters21_correctCertificate : PLift (parameters21.Agrees uniformTable21.slope uniformTable21.budget uniformTable21.offset) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem parameters21_correct : parameters21.Agrees uniformTable21.slope uniformTable21.budget uniformTable21.offset := parameters21_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def plan : GroupProduct residueMap9 where
  points := 8
  denominator := 12
  positive := by decide
  evaluate := evaluate
  recover := recover
  basis c := by
    change Fin 6 at c
    fin_cases c
    · exact basis0
    · exact basis1
    · exact basis2
    · exact basis3
    · exact basis4
    · exact basis5

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic9
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec21 : RegionSpec 524288 where
  layout := bandLayout524288
  width := 104
  phi := 12
  error := 191
  parameters := parameters21
  slope := uniformTable21.slope
  budget := uniformTable21.budget
  offset := uniformTable21.offset
  agrees := parameters21_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry21P0S2 : regionSpec21.fullGeometry 0 2 :=
  geo524288_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry21P1S2 : regionSpec21.fullGeometry 1 2 :=
  geo524288_1_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase21P0S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤170731)
    (value : {v : ℕ // v=(regionSpec21.evaluateLocal 0 2 u regionGeometry21P0S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec21.evaluateLocal 0 2 u regionGeometry21P0S2 d a h).withValue value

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
private noncomputable def lower81920 := store false 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower86016 := store false 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower90112 := store false 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower94208 := store false 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower98304 := store false 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower102400 := store false 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower106496 := store false 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower110592 := store false 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower114688 := store false 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower118784 := store false 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower122880 := store false 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower126976 := store false 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower131072 := store false 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower135168 := store false 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower139264 := store false 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower143360 := store false 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower147456 := store false 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower151552 := store false 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower155648 := store false 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower159744 := store false 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower163840 := store false 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower167936 := store false 167936 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower169984 := store false 169984 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170496 := store false 170496 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170624 := store false 170624 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170688 := store false 170688 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170720 := store false 170720 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170728 := store false 170728 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170730 := store false 170730 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec21.width (regionSpec21.cell 0 2 false) 0 170731 :=
  (((((lower0).join ((lower4096).join (lower8192))).join ((lower12288).join ((lower16384).join (lower20480)))).join (((lower24576).join ((lower28672).join (lower32768))).join ((lower36864).join ((lower40960).join (lower45056))))).join ((((lower49152).join ((lower53248).join (lower57344))).join ((lower61440).join ((lower65536).join (lower69632)))).join (((lower73728).join ((lower77824).join (lower81920))).join ((lower86016).join ((lower90112).join (lower94208)))))).join (((((lower98304).join ((lower102400).join (lower106496))).join ((lower110592).join ((lower114688).join (lower118784)))).join (((lower122880).join ((lower126976).join (lower131072))).join ((lower135168).join ((lower139264).join (lower143360))))).join ((((lower147456).join ((lower151552).join (lower155648))).join ((lower159744).join ((lower163840).join (lower167936)))).join (((lower169984).join ((lower170496).join (lower170624))).join (((lower170688).join (lower170720)).join ((lower170728).join (lower170730))))))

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
private noncomputable def upper81920 := store true 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper86016 := store true 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper90112 := store true 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper94208 := store true 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper98304 := store true 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper102400 := store true 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper106496 := store true 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper110592 := store true 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper114688 := store true 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper118784 := store true 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper122880 := store true 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper126976 := store true 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper131072 := store true 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper135168 := store true 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper139264 := store true 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper143360 := store true 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper147456 := store true 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper151552 := store true 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper155648 := store true 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper159744 := store true 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper163840 := store true 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper167936 := store true 167936 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper169984 := store true 169984 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170496 := store true 170496 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170624 := store true 170624 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170688 := store true 170688 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170720 := store true 170720 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170728 := store true 170728 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170730 := store true 170730 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec21.width (regionSpec21.cell 0 2 true) 0 170731 :=
  (((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join ((upper36864).join ((upper40960).join (upper45056))))).join ((((upper49152).join ((upper53248).join (upper57344))).join ((upper61440).join ((upper65536).join (upper69632)))).join (((upper73728).join ((upper77824).join (upper81920))).join ((upper86016).join ((upper90112).join (upper94208)))))).join (((((upper98304).join ((upper102400).join (upper106496))).join ((upper110592).join ((upper114688).join (upper118784)))).join (((upper122880).join ((upper126976).join (upper131072))).join ((upper135168).join ((upper139264).join (upper143360))))).join ((((upper147456).join ((upper151552).join (upper155648))).join ((upper159744).join ((upper163840).join (upper167936)))).join (((upper169984).join ((upper170496).join (upper170624))).join (((upper170688).join (upper170720)).join ((upper170728).join (upper170730))))))

end Phase21P0S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue21_0_2_false : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 0 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout524288 phaseRoom524288 _ _ _ (by decide) _ _ _ 0 2 false Phase21P0S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue21_0_2_true : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 0 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout524288 phaseRoom524288 _ _ _ (by decide) _ _ _ 0 2 true Phase21P0S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

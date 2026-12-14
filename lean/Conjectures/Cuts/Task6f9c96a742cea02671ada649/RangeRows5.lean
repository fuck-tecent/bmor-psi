import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeEstimates

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on the wheel rank recurrence of @wanyank and the Astra prime pilot.
Codex, 2026-12-12. Modified to certify the directed residue errors and cache exact counts at one billion. -/

namespace Goldbach.PrimePilot.Q5
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.WordOps PrimePowerAP.Period PrimePowerAP.Rank
open PrimePowerAP.Packing

def rho : ℚ := 4777574400/131710070791
theorem profile : Bounds 1939938 414720 13080222 13494942 :=
  test_sound (ps:=[2, 3, 7, 11, 13, 17, 19]) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

def phaseRank := step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 3 1 (rank0 2))))))
theorem phaseRankOk : RankCorrect 2 1939938 phaseRank := by
  have s0 := initial (q:=2) (by decide)
  have s1 := extend (p:=3) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s0
  have s2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s1
  have s3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s2
  have s4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s3
  have s5 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s4
  have s6 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s5
  exact s6


def fullRank := step 5 41 1 (step 5 37 3 (step 5 31 1 (step 5 29 4 (step 5 23 2 (step 5 19 4 (step 5 17 3 (step 5 13 2 (step 5 11 1 (step 5 7 3 (step 5 3 2 (step 5 2 3 (rank0 5))))))))))))
theorem fullRankOk : RankCorrect 5 304250263527210 fullRank := by
  have s0 := initial (q:=5) (by decide)
  have s1 := extend (p:=2) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide) s0
  have s2 := extend (p:=3) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s1
  have s3 := extend (p:=7) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide) s2
  have s4 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s3
  have s5 := extend (p:=13) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s4
  have s6 := extend (p:=17) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide) s5
  have s7 := extend (p:=19) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide) s6
  have s8 := extend (p:=23) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s7
  have s9 := extend (p:=29) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide) s8
  have s10 := extend (p:=31) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s9
  have s11 := extend (p:=37) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide) s10
  have s12 := extend (p:=41) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s11
  exact s12


def low0 := initialLower 5 1939938 414720 13080222 1163963 phaseRank
def high0 := initialUpper 5 1939938 414720 13494942 1163963 phaseRank
def low1 := nextLower 5 2 low0 high0
def high1 := nextUpper 5 2 low0 high0
def low2 := nextLower 5 4 low1 high1
def high2 := nextUpper 5 4 low1 high1
def low3 := nextLower 5 1 low2 high2
def high3 := nextUpper 5 1 low2 high2
def low4 := nextLower 5 3 low3 high3
def high4 := nextUpper 5 3 low3 high3
def low5 := nextLower 5 1 low4 high4
def high5 := nextUpper 5 1 low4 high4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem uniform : ErrorBound 5 LogShort.wheel (rho:ℝ) 223 := by
  have h0 := directedBase (q:=5) (z:=1163963) (by decide) (by decide) (by decide)
    (by decide) phaseRankOk profile (by decide +kernel)
  have h1 := directedLift (p:=23) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 := directedLift (p:=29) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 := directedLift (p:=31) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 := directedLift (p:=37) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 := directedLift (p:=41) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have bounds : ∀ a : Fin 5, a.val.Coprime 5 → -(2163030870:ℤ) ≤ low5 a.val ∧ high5 a.val ≤ (2163030870:ℤ) := by decide +kernel
  have last := transportBound (directedUniform (by decide) h5 bounds) (by decide) (by decide)
  intro a ha hc t ht
  have ans := last a ha hc t ht
  norm_num [rho] at ans ⊢
  exact ans

def rankAt (a : ℕ) := lane 32 a 0x2297d0a02297d0702297d0602297cfd00000000
def fast (a n : ℕ) := if n=1000000000 then rankAt a else fullRank a n
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem atB : ∀ a : Fin 5, a.val.Coprime 5 → rankAt a.val = fullRank a.val 1000000000 := by decide +kernel

theorem correct : RankCorrect 5 LogShort.wheel fast := by
  intro a ha hc t
  rw [sameCount (w:=304250263527210) hc (by decide) (by decide)]
  have he := fullRankOk a ha hc t
  by_cases h : t=1000000000
  · subst t
    exact he.trans (atB ⟨a,ha⟩ hc).symm
  · simpa only [fast,ite_eq_right h] using he

end Goldbach.PrimePilot.Q5
end

section
/- Apache License 2.0. Based on @albertlong007 Task2ad0eab4 and the Astra prime pilot.
Codex, 2026-12-12. Modified to combine verified endpoint credits with unit permutations and exact rational rounding. -/

namespace Goldbach.PrimePilot.Q5
open Group
def g : ResidueTable 5 :=
  ⟨4,0x3040201,0x203010000,0x10203030001020203000101020300,by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 3072 in
theorem valid : g.Valid := by
  unfold ResidueTable.Valid
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 3072 in
theorem cyclic : ∀ c r : Fin g.count,
    g.difference c.val r.val = (c.val+g.count-r.val) % g.count := by decide +kernel
end Goldbach.PrimePilot.Q5

namespace Goldbach.PrimePilot.Q5
open PrimePowerAP.Packing Bucket

def active (t : ℕ) := lane 8 t 0x9c9c9c9c9b9b9b9b9b9b9a9a9a9a9a9a9a9a9999999999999898989898989797979796969696969696969696969696969595959595959494949494949393939392929292929292929191919191919191919190909090909090908f8f8f8f8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8d8d8d8d8c8c8b8b8b8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8989898988888787878786868686868686868686868686868585858585858585858584848383838382828181818181818181818180807f7f7f7f7f7f7f7f7f7f7f7f7e7e7e7e7e7e7e7e7e7e7d7d7d7d7d7d7d7d7d7d7d7d7d7d7c7c7c7c7b7b7b7b7b7b7b7b7a7a7a7a79797979797978787878787878787777777776767676767675757575757574747474747474747373737373737373737372727272727272727171717171717171717170707070707070706f6f6f6f6f6f6e6e6e6e6d6d6d6d6d6d6d6d6d6d6d6d6c6c6b6b6b6b6b6b6a6a6a6a6a6a6969696968686767676767676767676766666666666666666666666665656464646463636363636362626262626261616060606060605f5f5f5f5f5f5e5e5e5e5e5e5e5e5e5e5d5d5d5d5d5d5c5c5b5b5b5b5b5b5a5a5a5a5a5a5959595959595959595958585858585857575757575757575757575757575757575756565555555555555555555555555454545454545353535352525252525252525151515150505050505050504f4f4f4f4f4f4f4f4f4f4f4f4e4e4e4e4d4d4c4c4c4c4b4b4b4b4b4b4b4b4a4a4a4a4a4a4949494948484848484847474646464646464646464645454444444444444444444443434343434343434242424241414141414141414040404040403f3f3f3f3e3e3e3e3e3e3d3d3d3d3d3d3c3c3c3c3c3c3c3c3b3b3b3b3b3b3a3a3a3a39393838383838383838383837373737373736363636363636363636363636363535353534343333333332323232323232323232323232323131313131313131313130302f2f2f2f2e2e2e2e2e2e2d2d2c2c2c2c2c2c2b2b2b2b2b2b2a2a2a2a2a2a292929292929292929292828272727272727262626262525242424242323232323232323232323232222222222222222222222222121202020201f1f1e1e1e1e1e1e1e1e1e1e1d1d1c1c1c1c1c1c1b1b1b1b1b1b1a1a1a1a19191919191918181818181817171616161616161616161615151414141414141313131312121212121212121212121212121111111110100f0f0f0f0e0e0d0d0d0d0c0c0c0c0c0c0c0c0b0b0b0b0b0b0a0a0a0a09090909090908080707070706060606060605050404040404040303030303030202020201010101010101010101010101010101010101010101010101010101010101010101010101010101010100
def slopes (i : ℕ) := lane 40 i 0x3e4223c3603e684a22403e8eaba2803eb55d19603edc4b65403f037746903f2acca2d03f52b5eb803f7adff0403fa34b84603fcbe344e03ff4d48230401e37cc704047f821c04071e79a20409cc9228040c7dc655040f308b0b0411e6764f0414a7a36304176c1918041a32360f041cfba77e041fd100940422af199504258ef9120428726c27042b57ac60042e46106e0431364f64043431e1da043737281a043a4a6fa0043d61cf7d04408181190443a56c750446cfc40d044a02d544044d3a556d045078933b0453bdab2a04570c137a045a666bed045dca901104613b447a0464b649b60468393486046bc17714046f5a242f0472f59c990476999137047a462a54047df89d600481ae046704857277340489499c69048d23f174049104b6230494ef4b000498e3e233049cdbdaeb04a0de1b3a04a4ead8ec04a9098e5f04ad33590104b160e2a904b599d24704b9de66b704be36f48104c29bd90b04c72774af04cbb787d504d06324bc04d51d04a704d9e0975c04deb8090104e399a8ca04e890276f04eda74b9804f2c9b1dd04f7f1cbf204fd2573fb050270d6070507ce938d050d38d56d0512b64cd505183a49d7051ddfd0d005238c3e2805295c2e7d052f49ce11053546b81f053b6328a20541981b3e0547ddd2f2054e3d5eef0554b79769055b56c399056212bff20568e27ea3056fbc4a3b0576ca206c057df8b2920585787797058d10c5430594b593d8059c73e15d05a490e69305acf7506105b56d086005be02067e05c6c7a8f005cf9dfd9a05d8a7eef705e1e7e5f705eb6077c705f53da45a05ff2ff281060963d29a0613c55201061e3e3b680628e73b5d06342b6f7d06401d8f9a064c2ebbbd06587fee180664f224ff0672146497067f5c3558068d19efbe069b560cd006a9eb96f706b90fcffa06c8ce0ea506d8c2663506e9dc942f06fb36ac68070d5c390907201416b107351da311074aecd1f40761245ca1077838c769078fc231c607a84414a507c2f9e96407df9e0b3407fdb56c4c081e45f4ef083fc1528c08633c6954088a34eb4508b27f9d0108df5a02420911ee3df8094936f64e0000000000

def limits : ℕ → ℕ
  | 1 => 0x125a172607efd92509c67195bc8a83fcfcfb4641418b698cdb1fa08c2db1708ed02955033146e8064a28ca2333fbf5ea4dd189fa63980808bcfb6639a1f4567ccd5d0a02273df3d81ec9119ec086d9c5884f43933e3343e79372235de1b3c28edebdd0b9ddb27deec854ed0ed051742675a23ae4a2113a5e98a0d1079cf60c7980834e5e66f69a416720e47dfa2093894be5613029c11330125804dec0416ea3fa6e7b802679fb36cb727e3efb9b2c993d157d4d79bd4bc13e66ae990df01ef3502a9aa24f59a484f61c679cd07a666953c66759400edddf333aac47deed996460acc275cc95b8910cba663ca124f8dcf317339126ee59880b90b0b71cc23edd633b8a603c183929c32fac6d72e2df979d6f58736f4bb25734413725cafc96ad1b52de6732956d896ba8ac4dc6b4b40eed085b525924d63689a72c21252c1ed195d7f30d5067cacfaa9f77b36559b0091e9972a5c6b5276c994f5acf8db63ca5e93f1163165212a0f4618528985c3146c09413b5cb1c5ec9eda1883b2ee4e8b57daa97126d4e4bf08b5933214928d58c97cdc5ab12b24b058adacd4f2512254c20a59250cc9c6551c90c46574ba8a47817de9a941235068cc269f91701636194ec89bff4b5c26e43ffad88d535218fc2423298908fdb65fd4b482bef6ac0252407fc14115251fd00d1c08908fb01f321947c7bc1e53f7a3a3d018f8f4d1b1e112524b28b8ed0c645a945474c80cba9a263984fde7ad0f1c5314b596858df1d7dd0a41c6dd195efea0a360a623d09011a9607d7f67e8d137a8cd33e466dfce44e9ea3291fb4e5cf118da19682e768c35a38e433ac5ff234d7a9ce2f1bcbf0d8e3171f4b579a708b585b8a0837459090cbd09b22ba7c65edcd51565b30484688a7bc874343345225d79af9922836d26efcc513ad9033885e899feed02e2cc4b48cba3895224c9301c98a511f715738a5088c4cd84a327c4470e6611136215de3660c971041c3f64e4a87ea619d762443d9f2ed9c91a1df5e0afd0890e8e2823ca438710b4d31220c36d2fb5b39021a90a288d47d0cdc2480923d86380175ec1e4300fe03248ea172ff16e30710b2c34e9183685603eb29d1a42953ae7ff8ca13d301dae863097e31116a2f8489855cb316c22a03e1738ae107a4624484d07d28385fc2483b3fa02c51141bf6586890820d26b501383d0629a032901c82e006e4780d4155a3f7fc86209da78483c2f0483fe1ed615820d76698a09c0ec8eb3c48460693ac1e001f02e1a7fb5c0d813ce8ac5c054084865e0b8260355438cec11014391f19c07806e5380a802c01d8cb26b80e002087222804ffaab6cf24008000000000
  | 2 => 0x124a17260791191509c6716f048283fcfce4063d418b69805f1da08c2dac468dd0295500204668064a2786a2f3fbf5e99e5169fa6397c188a4fb663976f44a7ccd5cf8d2213df3d816d50f9ec086d61d86cf43933be3c2e79372227b2133c28ede6ed079ddb27dc0682ced0ed0328c1275a23ad97a053a5e989a63009cf60c769c7f4e5e66f5b1bf6720e47d6a5f73894be523af99c1132ff8b7c4dec0416a63da6e7b8022a1eb36cb727a64f39b2c993a3178cd79bd4a78bc26ae990d905dd3502a9a94aec9a484f60ec754d07a666513a267594008e5cd333aac4706e4996460ab60714c95b8902538263ca124999bd3173390e9adc9880b90a326d4c23edd5f0362603c183855ad2fac6d708ed4979d6f565469cbb25732fb3465cafc964e19f2de6732584cd96ba8ac1fe65cb40eecf3f3265924d62aa1912c2125284ac695d7f30af9624acfaa9dd1b0a559b0080e9832a5c6b4a98bf94f5acf5fc5eca5e93ef702ee5212a0eb717328985c2ae4b79413b5c83d5ac9eda186952ce4e8b57d1b56126d4e4bcacad933214906b54c97cdc59c8a964b058ad1d54125122549c29e9250cc9c444ec90c4656c127247817de3a535235068c73e9991701633f64bc89bff4a14a5a43ffad7fd929218fc23bd092908fdb63d948482bef69d6a3e407fc13df91d1fd00d19a28c8fb01f2ff44547bc1e536ba223d018f8c310d1e1125224e858ed0c644c742474c80cb0320e3984fddeb5031c5314af387f8df1d7da2b3ec6dd195db71ee360a622f0cf31a9607d30e778d137a8aaf3ac66dfce3071ce3291fb4560e318da1962da6f8c35a38ca336c5ff234cd29b22f1bcbe9ecd5171f4b54c4688b585b89a733459090cc251962ba7c65dc4c91565b30608628a7bc8748c3045225d796497a2836d270c4b913ad90339859899feecfcc2ac4b48cb99094224c9301b789d11f71571204c88c4cd83bd2544470e6569922215de364ec8f1041c3f3e44687ea619b5522c3d9f2ecb310e1df5e0a6e0850e8e281fee408710b4d22a1f436d2fb50b8f21a90a27fec750cdc247cba3986380175041c4300fe027c8da172ff165486b0b2c34e2d03485603eafc619c2953ae6600ca13d301d1f463097e310c222f8489855b1116c22a03e02f0ae107a461b584d07d283821e2483b3fa01d611c1bf65859e0860d26b4fde03f0629a030181d82e006e3880dc155a3f80386609da7846e02f0483fe1c6015820d76694c09c0ec8eb3cb8460693ac1ca42102e1a7fb440e813ce8abec05c084865d630260355438b900f014391ef3005806e537fbd02401d8cb1c480a00208720c802ffaab6cdb0008000000000
  | 3 => 0x126a172607ec792509c671917c8e83fcfcf4d243418b698b9320a08c2db0798f502955022bc728064a2832a373fbf5ea211199fa6397ec88bcfb66398b9c567ccd5cfd8e273df3d8196b119ec086d78487cf43933c894367937222746173c28ede3eb099ddb27dbeb83ced0ed030d41675a23ad30a073a5e9899f5029cf60c7680804e5e66f4f13fa720e47d639fb3894be523afc9c1132ffa67d4dec041601be26e7b802311ed36cb727a66f49b2c993a17794d79bd4a793c26ae990d379dd3502a9a3bcec9a484f5f89754d07a665adba66759400359cf333aac4178e5996460a87e71cc95b88f65b8a63ca124409c13173390e98de9880b908ce6e4c23edd54bb6e603c18339db32fac6d6dfcd8979d6f54ef6b4bb25732fa3525cafc95f51a72de6732580d196ba8ac1e1684b40eecf3e33a5924d63021992c21252848cb95d7f30c5964cacfaa9e74322559b00858d8d2a5c6b4d22c494f5acf5e0614a5e93f012b025212a0eb017d28985c2a76bc9413b5c8215cc9eda18737ada4e8b57d1496726d4e4b9b6b09332148ed556497cdc590b2a24b058ad1694725122546cca19250cc996a50490c465546a7e47817ddd4d3d235068c3dc9c91701632604dc89bff49f8a6a43ffad7f6533218fc23b6098908fdb62434bc82bef6918a56407fc13295271fd00d16ac918fb01f2e5e47c7bc1e51f22363d018f80d1171e11251f58898ed0c6436743c74c80cb01a1a3984fdde3d091c5314aec6828df1d7da0d4046dd195db59fe360a622e94fd1a9607d01a7c8d137a89503d466dfce3051e63291fb45b8ef18da1965bc758c35a38cba39c5ff234ceb9c62f1bcbf01ce1171f4b58106e8b585b89f436459090cb9f1aa2ba7c6592cd11565b3010c678a7bc873663345225d78c41922836d26660c313ad9031165d899feecfe22cc4b48cb98e95224c930160ca511f7156e365188c4cd826227c4470e6567136215de35f80971041c3f0fa4a87ea6199c62443d9f2ebf911e1df5e0a6608b0e8e281fe4438710b4d0d121436d2fb5089021a90a27f6c7d0cdc247cae3d86380173ac1e4300fe02798ea172ff164c8730b2c34e25c3885603eafa61b42953ae6f88d213d301d17c65097e310e86308489855af417422a03e0138ae107a461ae44d07d28382182483b3fa00861141bf6584e98860d26b4f3083f0629a02d421e82e006e2360e4155a3f6b586a09da784194310483fe198816820d7666970a40ec8eb27d84a0693ac17502302e1a7f8cc0f813ce8abf5064084865d5b02e035543863c13014391ec5407806e537e6803401d8cb1ba8120020871b7804ffaab6cd86008000000000
  | 4 => 0x11da172607ef68dd09c67196646a83fcfcf5fa33418b6989fd17a08c2db01d8b50295501d44568064a28226293fbf5e9f67129fa6397de1884fb663981cc3a7ccd5cfa5e193df3d819c30a9ec086d8a884cf43933cf1c1e7937222c420b3c28ede745039ddb27dc8580ced0ed03313fe75a23ad5e1fb3a5e98993afb9cf60c771b7cce5e66f575bde720e47d611ed3894be5414f59c1133018a7a4dec04172a3ce6e7b802809e336cb727c3ef09b2c993ab0774d79bd4b413b26ae990db71d73502a9a892e99a484f60e273cd07a666d539a6759400b4dcb333aac464ce4996460aa95714c95b88fe8b8263ca124bf9bd317339106edd9880b90a266dcc23edd672b66603c1840adaf2fac6d73e0d5979d6f579069cbb25733c23465cafc967459f2de673275acd96ba8ac27c664b40eed00632a5924d63221912c21252a22c695d7f30c3762cacfaa9e3a30e559b008279832a5c6b4d80c094f5acf67b5f4a5e93efd8af65212a0eae17728985c29c4b99413b5c8bc5b49eda186fdad24e8b57d1296326d4e4ba7eae9332148ee855c97cdc598e29e4b058ad145472512254792a19250cc9a3950490c465585a7e47817ddb0d3d235068c21a9c91701632724d489bff497b26243ffad7f452f218fc23aae95908fdb625649c82bef699ba46407fc1385d1f1fd00d17768e8fb01f2e724647bc1e5231a2e3d018f8691131e11252020888ed0c644bc43474c80cb262123984fdde21051c5314ae18808df1d7daa73fc6dd195e7a9f6360a62337cf91a9607d3647a8d137a8be53c466dfce3ca1de3291fb4fa0eb18da19689a738c35a38e9338c5ff234e4f9be2f1bcbf714db171f4b5d6c6b8b585b8d0c34c59090cd601a22ba7c665f4cd1565b30844648a7bc875fa3145225d79e69822836d2711cbb13ad9034645a899feed0812b44b48cb9b694224c93018f49d11f7156f0c4c88c4cd83ba2544470e658f922215de362688f1041c3f1d04587ea6199e32243d9f2ec7d10a1df5e0a66c810e8e2821c03f8710b4d2271ec36d2fb5310f21a90a27f74750cdc247e863986380175001c4300fe02a18da172ff164d0690b2c34e1c63285603eb0451842953ae6c68ba13d301d18859097e310c882a8489855a5c14422a03dfa109a107a461aec4307d28383ea2083b3fa01d50f41bf65856a8720d26b4f8ac370629a02e161982e006e3850c4155a3f78f85a09da784470290483fe1a5e12820d7667670840ec8eb35703e0693ac1a2c1d02e1a7fbfe0c813ce8ac9404c084865d85022035543891c0f014391ed2e05806e537fb402401d8cb1e500e0020871e5402ffaab6cd0a008000000000
  | _ => 0

def budget (a t : ℕ) : Amount :=
  let i := active t
  let s := slopes i
  let y := lane 49 i (limits a)
  let x : ℤ := ((y % 1099511627776 : ℕ):ℤ)-549755813888
  ⟨s,s+i,x,x+((y/1099511627776:ℕ):ℤ),i⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private noncomputable def cert1 : PLift (∀ t : Fin 1000, sameFields (budget 1 (t.val+1))
    (next 5 1 1099511627776 (t.val+1) fast rho (budget 1 t.val)) = true) := ⟨by decide +kernel⟩
theorem table1 : ∀ t ≤ 1000, budget 1 t = tabulate 5 1 1099511627776 fast rho t :=
  certify_table fast rho _ (by decide +kernel) (fun t => equal_fields (cert1.down t))

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private noncomputable def cert2 : PLift (∀ t : Fin 1000, sameFields (budget 2 (t.val+1))
    (next 5 2 1099511627776 (t.val+1) fast rho (budget 2 t.val)) = true) := ⟨by decide +kernel⟩
theorem table2 : ∀ t ≤ 1000, budget 2 t = tabulate 5 2 1099511627776 fast rho t :=
  certify_table fast rho _ (by decide +kernel) (fun t => equal_fields (cert2.down t))

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private noncomputable def cert3 : PLift (∀ t : Fin 1000, sameFields (budget 3 (t.val+1))
    (next 5 3 1099511627776 (t.val+1) fast rho (budget 3 t.val)) = true) := ⟨by decide +kernel⟩
theorem table3 : ∀ t ≤ 1000, budget 3 t = tabulate 5 3 1099511627776 fast rho t :=
  certify_table fast rho _ (by decide +kernel) (fun t => equal_fields (cert3.down t))

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private noncomputable def cert4 : PLift (∀ t : Fin 1000, sameFields (budget 4 (t.val+1))
    (next 5 4 1099511627776 (t.val+1) fast rho (budget 4 t.val)) = true) := ⟨by decide +kernel⟩
theorem table4 : ∀ t ≤ 1000, budget 4 t = tabulate 5 4 1099511627776 fast rho t :=
  certify_table fast rho _ (by decide +kernel) (fun t => equal_fields (cert4.down t))

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem table_ok (a : ℕ) (hu : a < 5) (hc : a.Coprime 5) :
    ∀ t ≤ 1000, budget a t = tabulate 5 a 1099511627776 fast rho t := by
  have lo : 1 ≤ a := by
    by_contra! ht
    have : a=0 := by omega
    subst a
    exact (by decide : ¬ Nat.Coprime 0 5) hc
  interval_cases a
  · exact table1
  · exact table2
  · exact table3
  · exact table4

end Goldbach.PrimePilot.Q5
end

section
/- Apache License 2.0. Based on the wheel rank recurrence of @wanyank and the Astra prime pilot.
Codex, 2026-12-12. Modified to certify the directed residue errors and cache exact counts at one billion. -/

namespace Goldbach.PrimePilot.Q3
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.WordOps PrimePowerAP.Period PrimePowerAP.Rank
open PrimePowerAP.Packing

def rho : ℚ := 9555148800/131710070791
theorem profile : Bounds 170170 46080 709800 755880 :=
  test_sound (ps:=[2, 5, 7, 11, 13, 17]) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

def phaseRank := step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2)))))
theorem phaseRankOk : RankCorrect 2 170170 phaseRank := by
  have s0 := initial (q:=2) (by decide)
  have s1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s0
  have s2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s1
  have s3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s2
  have s4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s3
  have s5 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s4
  exact s5


def fullRank := step 3 41 2 (step 3 37 1 (step 3 31 1 (step 3 29 2 (step 3 23 2 (step 3 19 1 (step 3 17 2 (step 3 13 1 (step 3 11 2 (step 3 7 1 (step 3 5 2 (step 3 2 2 (rank0 3))))))))))))
theorem fullRankOk : RankCorrect 3 304250263527210 fullRank := by
  have s0 := initial (q:=3) (by decide)
  have s1 := extend (p:=2) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s0
  have s2 := extend (p:=5) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s1
  have s3 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s2
  have s4 := extend (p:=11) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s3
  have s5 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s4
  have s6 := extend (p:=17) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s5
  have s7 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s6
  have s8 := extend (p:=23) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s7
  have s9 := extend (p:=29) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s8
  have s10 := extend (p:=31) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s9
  have s11 := extend (p:=37) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) s10
  have s12 := extend (p:=41) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) s11
  exact s12


def low0 := initialLower 3 170170 46080 709800 113447 phaseRank
def high0 := initialUpper 3 170170 46080 755880 113447 phaseRank
def low1 := nextLower 3 1 low0 high0
def high1 := nextUpper 3 1 low0 high0
def low2 := nextLower 3 2 low1 high1
def high2 := nextUpper 3 2 low1 high1
def low3 := nextLower 3 2 low2 high2
def high3 := nextUpper 3 2 low2 high2
def low4 := nextLower 3 1 low3 high3
def high4 := nextUpper 3 1 low3 high3
def low5 := nextLower 3 1 low4 high4
def high5 := nextUpper 3 1 low4 high4
def low6 := nextLower 3 2 low5 high5
def high6 := nextUpper 3 2 low5 high5

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem uniform : ErrorBound 3 LogShort.wheel (rho:ℝ) 285 := by
  have h0 := directedBase (q:=3) (z:=113447) (by decide) (by decide) (by decide)
    (by decide) phaseRankOk profile (by decide +kernel)
  have h1 := directedLift (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 := directedLift (p:=23) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 := directedLift (p:=29) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 := directedLift (p:=31) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 := directedLift (p:=37) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 := directedLift (p:=41) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have bounds : ∀ a : Fin 3, a.val.Coprime 3 → -(145495350:ℤ) ≤ low6 a.val ∧ high6 a.val ≤ (145495350:ℤ) := by decide +kernel
  have last := transportBound (directedUniform (by decide) h6 bounds) (by decide) (by decide)
  intro a ha hc t ht
  have ans := last a ha hc t ht
  norm_num [rho] at ans ⊢
  exact ans

def rankAt (a : ℕ) := lane 32 a 0x452fa060452fa0e00000000
def fast (a n : ℕ) := if n=1000000000 then rankAt a else fullRank a n
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem atB : ∀ a : Fin 3, a.val.Coprime 3 → rankAt a.val = fullRank a.val 1000000000 := by decide +kernel

theorem correct : RankCorrect 3 LogShort.wheel fast := by
  intro a ha hc t
  rw [sameCount (w:=304250263527210) hc (by decide) (by decide)]
  have he := fullRankOk a ha hc t
  by_cases h : t=1000000000
  · subst t
    exact he.trans (atB ⟨a,ha⟩ hc).symm
  · simpa only [fast,ite_eq_right h] using he

end Goldbach.PrimePilot.Q3
end

section
/- Apache License 2.0. Based on @albertlong007 Task2ad0eab4 and the Astra prime pilot.
Codex, 2026-12-12. Modified to combine verified endpoint credits with unit permutations and exact rational rounding. -/

namespace Goldbach.PrimePilot.Q3
open Group
def g : ResidueTable 3 :=
  ⟨2,0x201,0x10000,0x10100,by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 3072 in
theorem valid : g.Valid := by
  unfold ResidueTable.Valid
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 3072 in
theorem cyclic : ∀ c r : Fin g.count,
    g.difference c.val r.val = (c.val+g.count-r.val) % g.count := by decide +kernel
end Goldbach.PrimePilot.Q3

namespace Goldbach.PrimePilot.Q3
open PrimePowerAP.Packing Bucket

def active (t : ℕ) := lane 8 t 0x9c9c9c9c9b9b9b9b9b9b9a9a9a9a9a9a9a9a9999999999999898989898989797979796969696969696969696969696969595959595959494949494949393939392929292929292929191919191919191919190909090909090908f8f8f8f8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8d8d8d8d8c8c8b8b8b8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8989898988888787878786868686868686868686868686868585858585858585858584848383838382828181818181818181818180807f7f7f7f7f7f7f7f7f7f7f7f7e7e7e7e7e7e7e7e7e7e7d7d7d7d7d7d7d7d7d7d7d7d7d7d7c7c7c7c7b7b7b7b7b7b7b7b7a7a7a7a79797979797978787878787878787777777776767676767675757575757574747474747474747373737373737373737372727272727272727171717171717171717170707070707070706f6f6f6f6f6f6e6e6e6e6d6d6d6d6d6d6d6d6d6d6d6d6c6c6b6b6b6b6b6b6a6a6a6a6a6a6969696968686767676767676767676766666666666666666666666665656464646463636363636362626262626261616060606060605f5f5f5f5f5f5e5e5e5e5e5e5e5e5e5e5d5d5d5d5d5d5c5c5b5b5b5b5b5b5a5a5a5a5a5a5959595959595959595958585858585857575757575757575757575757575757575756565555555555555555555555555454545454545353535352525252525252525151515150505050505050504f4f4f4f4f4f4f4f4f4f4f4f4e4e4e4e4d4d4c4c4c4c4b4b4b4b4b4b4b4b4a4a4a4a4a4a4949494948484848484847474646464646464646464645454444444444444444444443434343434343434242424241414141414141414040404040403f3f3f3f3e3e3e3e3e3e3d3d3d3d3d3d3c3c3c3c3c3c3c3c3b3b3b3b3b3b3a3a3a3a39393838383838383838383837373737373736363636363636363636363636363535353534343333333332323232323232323232323232323131313131313131313130302f2f2f2f2e2e2e2e2e2e2d2d2c2c2c2c2c2c2b2b2b2b2b2b2a2a2a2a2a2a292929292929292929292828272727272727262626262525242424242323232323232323232323232222222222222222222222222121202020201f1f1e1e1e1e1e1e1e1e1e1e1d1d1c1c1c1c1c1c1b1b1b1b1b1b1a1a1a1a19191919191918181818181817171616161616161616161615151414141414141313131312121212121212121212121212121111111110100f0f0f0f0e0e0d0d0d0d0c0c0c0c0c0c0c0c0b0b0b0b0b0b0a0a0a0a09090909090908080707070706060606060605050404040404040303030303030202020201010101010101010101010101010101010101010101010101010101010101010101010101010101010100
def slopes (i : ℕ) := lane 40 i 0x7c84478ac07cd09448807d1d5749007d6aba36c07db896ce707e06ee91007e559949807ea56bdad07ef5bfe4407f46970c807f97c68d707fe9a90810803c6f9c80808ff0471080e3cf37d08139924880818fb8ce2081e61164e0823ccecd608294f46fe082ed832680834646c560839f74f34083fa2016008455e3361084b1df25a0850e4d8830856af58f5085c8c211008626c9efc086863c3e7086e6e5067087494df73087ac39f2d088103026408874ad91c088d9f884c089405aaba089a74ab0c08a0f126a808a77b568608ae18272508b4ccd80b08bb95205308c276892508c96c939d08d072693c08d782ee5808deb4488e08e5eb396108ed33229d08f48c54d608fbf13aee09035c08fb090ae4ee9509129338ff091a47e3150922096c730929de962c0931c7c4920939b7b6020941bc36a00949d5b2040952131ce9095a66b22d0962c1c57d096b33a4b80973bccd97097c6de92b098537b23e098e4ee98509976f0fd009a0c6499e09aa3a097409b3c12ede09bd70122709c73351b809d1204f0209db4e975409e59363de09efe3980709fa4ae8180a04e1ac300a0f9d273c0a1a71aafc0a256c99cc0a307493d00a3bbfa1c10a47187c710a52b85d1a0a5e939c420a6a8d705d0a76c651630a8330369a0a8fbba6010a9c7abdfa0aa96f2eee0ab6ad874d0ac4257fff0ad1c4fd600adf78948f0aed9440f10afbf1653c0b0af0ef450b1a218a9c0b296b27c50b38e7c2cf0b4921cd3b0b59eea0d70b6ada10d40b7c040d100b8d8f51f40b9f3bfb480bb14fde020bc3cfcc010bd6c0efa00bea7b48c60bfe5fe5140c12c7a5460c278aa4130c3c7c76e10c51ce76cb0c6856df0b0c803b1f450c985d778a0cb0ffdc400cc9e44a0e0ce428c93e0cfeb86abf0d1a33df8a0d36ac19ad0d53d72dfa0d721f9fff0d919c1d540db184cc730dd3b928660df66d58d80e1ab8721a0e40282d6a0e6a3b462a0e95d9a3ef0ec248b9490ef0718ed90f1f8463920f508829500f85f3d2ce0fbf3c166e0ffb6ad89e103c8be9e3107f82a51c10c678d2ac111469d68e1164ff3a0611beb404871223dc7bf212926dec9d0000000000

def limits : ℕ → ℕ
  | 1 => 0x1b2c2e4c0f8c3d86138ce301bebb07f9f9d907598316d30c3da9c1185b5d01d36052aa02cd69300c944fc97457f7ebd3cada0bf4c72fb57cf5f6cc730c466ef99ab9f833337be7b032a997bd810daebaca5e8726795964af26e4453531f7851dbcd3b8cbbb64fb862c55da1da06ce622eb4475ae430d74bd31356b84b9ec18ed8ac15cbccdeae7602e41c8fabfefb71297ca5857ab82265ff9ebc5bd8082cebddadcf70044cee96d96e4f5d971b6593274b3b7daf37a9586db6d5d321b192d56a05534e1168b4909ec114b2da0f4ccc4058eceb2801146c166755889835db2c8c15444add92b711fcad66c794248f32af62e6721c7b54b1017211e5a95847dbab0d53ec078306a129b5f58dadf174baf3adeab6da45764ae6617d16b95f92c5b2875bcce64a4740ad751583649ed681dd9e9f4eeb249ac5c3a7158424a518535abafe6170d99559f553c824c2ab360107ea5d54b8d6983d2ba9eb59ec379454bd27df51496a42541d1ea455130b852e11fa8276b8fde8dd3db430d9a45e9d16afa1d2254da9c974510da664291e1c83d2f9b8b2a0402960b15a20df14a244a902af6a4a19934be7a52188cab823ca8f02fbb9d1df46a0d18904eca2e02c660874d137fe93f3b9e87ff5afe05cb431f84780ce3a11fb6c5cd705057ded325b7680ff8272adb53fa01a2fe6d89f603e5ed96b4f783ca542b527a031f0f15a53c224a42e4d09da18c88b266ce990195e8b2a7309fbbf018f38a6295ed0c49be3afb55c60cdba32bbf12fa6c14c464b177352c0fa53ab99a26f515c25b4cdbf9c6faad26523f692216331b432caa4ae986b4719a9564bfe469a40aa65e3797de894f2e3e96aedea496b0b714ba50cb212197f627e574f8cb815392acb6607dc9994f790e79d4b4a44baf25aa4e506da4d5d11f275b20643889933fdd9eba4149691973011e64992602db0ef23ee2add367591899b05c739488e1ccab19c242bbc6c3d8db208387e6046b8fd4c3359434c7b3e5d94419e3bebc15268cb1d1c504230638e2169a44330c6da5f6a5c17a352145012cb919b848fa1c5a8c7002e9242c4601fc04d515a2e5fe2cbdca9165869c5de518ac07d607b27c52a75cdec93627a603a8749512fc621bc04789130ab5dc22445407c02110620f48c37fc710fa50704e2368767f402cb1a437ecb0b188c61a4d69f2a45f0c53405e6a2d85c00dc62c1542ab47eefc89e13b4f087c8490907fc36f422841aeccfb70fc1d91d668b0760d275836643705c34ff516178279d157b508c1090cbaff83e06aa87111c1b028723daf80b80dca6fe8b04403b1963be81600410e3e9c06ff556d9b0c008000000000
  | 2 => 0x1afc2e4c0fd94d6e138ce32f2eaf07f9f9f333538316d31799a7c1185b61d2d26052aa04c768700c9450fdb3f7f7ebd44959dbf4c72fe6ecd5f6cc731e1e62f99aba048f2b7be7b0371f92bd810db1d2c7de87267a77636f26e445fb3157851dbd1b387bbb64fbb7ac25da1da07ec60aeb4475baa30174bd3139e37eb9ec18f0a2be5cbccdec055e6e41c8fb85eef71297ca9fd75b8226602b5b95bd8082e09dbedcf700512ed96d96e4fa536ab6593277cbb45af37a96a559ad5d321b71ac76a0553528b61b4909ec276af5a0f4ccd5ed72ceb28016ceb36675588dfd57b2c8c1575baa592b7120e954ac794249b929f62e67224614db1017216b2a5d847dbad06d26c078307d468f5f58dae6fd44af3adeb03ba0d764ae6811cfab95f92d21a795bcce6522f39ad751588329b5681dda0994ceb249ac68a66358424a56072fabafe61a2796d59f553da24aaab360114524f54b8d6a02524a9eb59ef5290d4bd27e14b47aa42541e51e375130b85e2d18a8276b94ab8a53db430f944429d16afae42194da9c97c3906a6642922e98052f9b8b49a3e6960b15ae79e14a244a94b0eea4a19937d97652188cad7bbaa8f02fbccfdd146a0d190eae6a2e02c6923725137fe951538a87ff5b0a71c1431f847c94dda11fb6c8e96d5057ded44836280ff827865ad3fa01a346ed39f603e6047684f783ca66533a7a031f14cd973c224a4414c89da18c8a21634e9901970b3127309fbc4b98338a6296358be9be3afb6ca5dcdba32bd132e66c14c46a696f352c0fa9c0b49a26f5173058ccdbf9c7472be6523f697d95b31b432cf2aaa986b471cc153cbfe469b62a925e3797e445452e3e96b366a096b0b716294f4b21219917a6e574f8cc475312acb660c649594f790eab549ca44baf37ca42506da4e23119275b2068c286933fdda1d23fc9691974239d64992603a10e523ee2ae50c7091899b08df37488e1ccbd41b242bbc6c9a4d3208387e746668fd4c337073247b3e5d9949863bebc151a8bf1d1c5043725d8e2169a4132dc6da5f6aac96635214506f0ad19b848fea0548c7002ea96294601fc05f61422e5fe2d1a49b165869ca624b8ac07d61ed24c52a75ce3e11a27a603a7c88912fc621d064289130ab74d1fc45407c1408f220f48c3dc0690fa507095e328767f4043c18437ecb0b6a8ba1a4d69f864590c53405fb22985c00dc79c1342ab47ef4f08e13b4f08d88430907fc383e1f841aecd1260ec1d91d66dd86e0d275835d43105c34ff660148279d159220741090cbb5203206aa8716cc15028723df5e0880dca6fff803403b19641201200410e3e2404ff556d9c58008000000000
  | _ => 0

def budget (a t : ℕ) : Amount :=
  let i := active t
  let s := slopes i
  let y := lane 49 i (limits a)
  let x : ℤ := ((y % 1099511627776 : ℕ):ℤ)-549755813888
  ⟨s,s+i,x,x+((y/1099511627776:ℕ):ℤ),i⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private noncomputable def cert1 : PLift (∀ t : Fin 1000, sameFields (budget 1 (t.val+1))
    (next 3 1 1099511627776 (t.val+1) fast rho (budget 1 t.val)) = true) := ⟨by decide +kernel⟩
theorem table1 : ∀ t ≤ 1000, budget 1 t = tabulate 3 1 1099511627776 fast rho t :=
  certify_table fast rho _ (by decide +kernel) (fun t => equal_fields (cert1.down t))

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private noncomputable def cert2 : PLift (∀ t : Fin 1000, sameFields (budget 2 (t.val+1))
    (next 3 2 1099511627776 (t.val+1) fast rho (budget 2 t.val)) = true) := ⟨by decide +kernel⟩
theorem table2 : ∀ t ≤ 1000, budget 2 t = tabulate 3 2 1099511627776 fast rho t :=
  certify_table fast rho _ (by decide +kernel) (fun t => equal_fields (cert2.down t))

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem table_ok (a : ℕ) (hu : a < 3) (hc : a.Coprime 3) :
    ∀ t ≤ 1000, budget a t = tabulate 3 a 1099511627776 fast rho t := by
  have lo : 1 ≤ a := by
    by_contra! ht
    have : a=0 := by omega
    subst a
    exact (by decide : ¬ Nat.Coprime 0 3) hc
  interval_cases a
  · exact table1
  · exact table2

end Goldbach.PrimePilot.Q3
end

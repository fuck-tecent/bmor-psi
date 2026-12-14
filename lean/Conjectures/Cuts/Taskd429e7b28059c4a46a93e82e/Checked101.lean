import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N101
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 101. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th101
open Pilot Threshold

def c : Thr.Cst := ⟨15900,439333,79233145574265478992388103728,8649522419893770922789447925760,44144787456000,281474976710656000000000,323,1000000000,100⟩
def s3 : Nat := 1461532277099396872528613884031586522730878372130
def jb : Nat := 988499
def row : Nat → Block
  | 0 => ⟨0,0,12385,997,160,0x8165ac12008481657fc8003b8165484a004a81653d02000f816526c4001e81650546002c8164fa02000f8164a0100078816494c2000f816450cc005b816417ca004c81640c82000f8163f584001f8163ea02000f8163a50c005c81638286002e8163488a004d8162f70e006d8162bc4a004e8162b082001001628d46002f81627584002081625206002f81622288003f81620ac400208161fec200108161e6c400208161c2c60030816192c8004081616e8600308160e8d600b38160dc82001081607a50008381606e020010815ffe520095815fd8c60032815fb3460032815f67cc0065815f288a0055815f1bc20010815f02440022815ef5820011815edc040022815eb5c60034815e5b8e0078815df3d0008a815dbf880046815d70cc0069815d2eca0058815cdf0c006a815cd1c20012815cb7040023815c8ec60036815c159200a2815becc60036815bc3c60037815b9ac60036815b63c8004a815b1eca005c815b11020012815abd8c006f815a778a005e815a69820012815a4d8400268159a35800e3815994c2001381597844002681594d06003a8158bc5400c18158734a006181584746003b81583882001481580c46003b8157ee8400278157dfc200148157b306003b81579544002881572c4e008c81570e0400288156d18800518156b344002981567608005181564806003d8156294400298155fb06003e81559e0c007c81555f8800538155014c007e8154a20c007f81547246004081545244002a81544242001681542204002b8154120200158153c14a006c81535f8c008281532e86004281531e0200158152fd04002c8152bb080058815289060043815267c4002c81525702001781523584002c8151bfce009d81516aca00728150d05200ce81508b08005c815056c60046815022860046814ef4e20192814ebec60048814eac820018814e3f8c0091814e1b040031814e08c20018814de4040031814dacc6004a814d9a420019814d6286004a814d3d440032814d2ac20018814c819200e2814c224a007f814baf4c009a814b7546004d814b61c2001a814b2786004d814aecc6004f814ac5840034814a4f0c009e8149ff48006a8149c3460051814986c600508149214a00878148cf88006d8148688a008a81485402001b81476dd6013381472e4600558146ee460055814698880072814658060057814616c600568145eb44003a8145d582001d8145a9c4003b8144e292010981449f86005a81448902001e8144180a009681440142001f81438f0a009881434a06005c81433302001f8142beca009b8142a742001f81426106005e814231c4003f8141a30c008f,0,⟨121016782701583,121016782701736,-152,-43472735,-43472581,154⟩⟩
  | 1 => ⟨0,12385,19275,2179,160,0x817a37c20009817a0d0c00398179fec400130179e946001d8179d406001c8179ccc2000a8179b746001c8179a8c4001481799346001c81797dc6001d81796806001d817960c2000a8178fb1c00878178cf4c003b8178c80200098178b94400148178b202000a01786fd2005881786104001481784388002781783484001481781708002881780086001d8177d3cc003c8177c50400148177ae86001e8177814c003c817779c2000a81776ac40014017735ce00470177100a003281770842000a0176e24a00338176cb46001f8176c3c2000a81769d8a003381765094006681763946001f817629c400158175fb4c003e8175e3c6001f0175c4c8002a8175b5040015817595c8002a81758604001481754f0e004a81753f04001581751f88002a8174f7ca00358174efc2000b8174801c009581747802000a81745fc60021817447c600208174378400158173fece004c8173ce0c00418173a54a003681738488002c81736bc6002181735346002181732a0a0037017311460021817308c2000b0172d70c00428172be0600228172ad840016817294460021817272c8002d817259860022817248c4001681720dce004f8171c9d0005a8171c142000c8171b0440016817196c6002381718e42000b81715acc004401714984001781712fc600238170f34e00508170e1c400188170bf08002e8170938a003a81708ac2000c81705f0a003a817044c6002381703bc2000c81702a44001781700708002f816fec860024816fdac40017816fd1c2000c816fc0040018816fa5460024816f8a860023816f66c80030816f55040018816f4c02000c816f1f0a003c816edfce0054016eb24a003d816ea942000c816e97040018816e72880031816e29500061816e2002000d816de88c004a816d82960088816d66860025816d5d02000d816d41060025816d2e440019016d24c2000d816d08860025816cd98a003f816c84120072016c4a8c004d816c078e0059816bf444001a816bd7460027816bb0880033816b760c004e816b58c60027816b4544001a816b008e005c816ae3060027816ac5460028816a89cc004f816a6c060028816a5804001a816a3a060028816a3002000e816a1c04001a8169fdc600298169b74e005e816998c6002881698484001b81696606002981695bc2000e81693d4600288168cc5600978168c1c2000e816883cc005381686f04001b81684fc6002a81683086002a01682602000e81680686002a8167f184001c8167e702000e816792900070816768080039816752c4001c81674802000f8166f29000728166c78800398166a706002b81669184001d81660ed800ae,0,⟨91205671238849,91205671239162,-310,-98741177,-98740863,314⟩⟩
  | 2 => ⟨0,19275,23976,3361,160,0x8187f984000f8187e98600158187c48e00318187a9ca00248187a4820007818774920040818764860015018759c4000e818754820008818749c4000e8187398600150187194c002b818709460016818703c200078186e34c002b0186c84a00248186c2c200088186b28600158186819200428186664a002481865606001681864008001d8186248a002581861f02000701860e86001681860384000f0185cc5400498185b08a002581859a48001e81858986001681856dca002581856842000881854c4a0025818546820008818535c60016818519ca00258185140200088184f80a00258184f24200088184d60a00268184d08200078184bf8600178184a30a00260184810c002d01847b42000801846fc4000f81845ec6001701844d86001781842b4c002d81842582000881841a04000f8183f1ce00368183e08600178183d50400108183cf4200078183a0d0003e81837e0c002e81836c860018818366c2000801835b04000f818343c8001f81833206001881830350003e8182f18600188182eb8200088182aad60056818298c6001881829302000881828106001881826f46001781826344001081825d8200088182398c00308181f7d600580181cd8e00388181bb4600188181af44001081818b0c0031818184c2000881817286001881816684001081816042000981814e06001881814204001001812f86001981810acc00318180f24800208180e60400110180cd4800218180bac6001881809c0a002a818095c2000881808944001081805dce003a01804b46001981803ec4001181803882000881800052004b817fed460019817fe0c40011817fb4ce003b817f950a002a817f8ec20008017f82040011817f7bc20009817f35d6005d817f2286001a817f0f860019817ef5c80022017ee286001a817ed5c40011817ebc080022817eaf040012817e9bc60019817e6e4e003d817e61840011817e5b020009817e33cc0034817dff900046817dec06001a817dd846001a817dbe080023817daa46001b817d9d040011817d8946001b017d6ec80023817d5ac6001a817d398a002d817d33020009817d118a002c017d0ac20009817ce98a002d817ce2c20008017cce86001b817cc1440012817cad06001b817ca6420009817c9206001b817c84840012817c7dc20009817c5bca002d817c4786001b817c1ecc0037817c03480024817bb8160065817bb1020009817ba3440012817b9c820009817b8ec40013817b73080025817b3b90004a017b34820009817af6120054817ae106001c017abdca002e817aa8c6001c817aa1c2000a817a6950004b817a62420009817a3eca0030,0,⟨77269798928600,77269798929073,-444,-149308113,-149307639,474⟩⟩
  | 3 => ⟨0,23976,27593,4517,160,0x819299020006819283ca001c81927f82000581927744000c81927302000581926a84000b81925dc6001181925982000601924d060011819237ca001c01921a0e00288191f3d200338191de4a001c8191cd4800178191c4c4000c8191b7c600110191b38200058191ab04000c8191731a004a81916a84000c81915d86001181915902000681913f4c002381913684000b81913242000681910b12003481910244000c8190fe0200058190f10600120190db0a001d0190d6c200068190c10a001d8190b3c600118190af4200068190a684000c81909986001201909502000581907f0a001e81907ac20006819071c4000b819064860012819053080017819045c6001281903886001281902b460012818fe89e0058818fdf84000c818fc04e002a818faa0a001e018f8f0c0024818f8a820006818f7d060012818f6f860012018f6684000c818f4b8c0024818f47020006818f39460012818f1e4c0024018f078a001e818ee7ce002b818ede84000c818eda020006818ed0c4000c818ea7d20037818e8c4c0025818e79c80018018e6c060013818e62c4000c818e50880019818e4744000c818e26ce002b818e19060012018e0b060013018de1520038818dd804000c818dca060013818dbc060013818dae060012818da9420006818d8d0c0026818d7f060013818d75c4000c018d54ce002c818d4b44000d818d38880019818d1c0c0026018d044a001f818cf6460013818cf1820007818cd98a001f818cd4c20007818cc6860013818cbd04000c818caec60013818ca0460014818c7ece002c818c7544000d818c70820006818c588a0021818c4a060013818c36c8001a818c28460013818c1e84000d818c19c20006818bfccc0027818be44a0020818bd5c60014018bc7460013018bb8860014818bb3c20006818b968c0027818b87c60014818b6f4a0020018b6a420007018b3e12003b818b254a0021018b07cc0027818b02c20007818af8c4000d818adb0c0028818ad6020007818ac7460013818abd44000e818ab8420006818aae44000e818a72580050018a6d420006818a5e460014818a3112003d818a2704000d818a17c60014818a12c20007018a0884000e8189e54e002f8189c6cc00280189bc84000e8189a848001b818998c6001581897f4a002201897a42000781897004000d81896086001581895b82000681894c060015818941c4000e81893c8200078189139000378188e4d2003e0188dfc200078188d544000d8188c5c600158188b108001c8188875000378188778600150188724200078188584a0023818853020007818813d8005481880944000e818804020007,0,⟨68735389428422,68735389429055,-562,-195857667,-195857033,634⟩⟩
  | 4 => ⟨0,27593,30543,5671,160,0x819b3a84000a819b1794002e819b060a0018819b02420004819af0ca0018819aed420004819ad1100026819acd820005019abc0a0017819aa34e0021819a9c04000a019a98820004819a834c001d819a718a0017819a66c6000f819a63420004819a518a0018819a4e020005819a3c0a0018819a3146000e019a2686000e819a1bc6000f819a18420004819a0d86000f019a064400098199f0cc001d8199d092002b8199bacc001d8199ac48001381998bd2002c819984840009819979c6000f81997602000581996b06000e01996046000f81995904000981995542000581994e04000a0199348e002281992d44000a01992982000581991e86000e0198f65600360198f28200050198eb44000a8198e78200058198d54a00188198c68800148198bf04000a81989dd2002c81989a420005019887ca0019019878c8001381987184000a81986646000f01984c4e00238198398a001981982ac800138198180a001981980cc6000f81980186000f8197f646000f8197f28200058197e746000f8197d48a00198197c946000f8197ba4800158197aec6000f0197a744000a8197a382000501979c04000a8197984200058197854a001981978182000581976acc001e01976344000a819757c6001081974c86000f81974882000581973d46000f819731c6000f81971eca001a8196fc52002e8196ed0800148196e544000a8196d9c600108196ca8800148196c2c4000a8196bec2000681969098003d81967d4a001a01967186001081966606000f8196568800158196430a001a81963f42000581962bca001a81961c080015819604cc001f8195f10a001a8195ed4200058195d98a001a0195d5c200068195cdc4000a8195c20600100195b24800158195a686000f81959ac60010819592c4000b81958706001081957708001581955392002f81954b84000b019527d2002f819523c20006819517c6001001950fc4000a0194ffc800160194f3c600108194dfca001a8194c3ce00268194ab8c00208194a384000b01949786001081947b4e002581946f06001101946704000a01946302000681944eca001b81944ac200058194364a001b81943242000681942606001081941e04000b819411c6001081940dc200068194018600108193f944000b8193e0cc00208193d48600118193c40800168193b7c600108193ab460011819396ca001b81938648001681937e04000b01937a0200060193654a001b81934012003281933386001081932f82000681932704000b01930a0e00278192fd8600118192f10600108192dc0a001c8192cb4800168192c304000c8192b646001001929d0c0022,0,⟨62642768666549,62642768667342,-672,-240644574,-240643780,794⟩⟩
  | 5 => ⟨0,30543,32744,6827,143,0x81a1a28c001881a19986000c81a19046000c01a18706000c81a16b92002581a16584000801a15c46000c81a13798003181a13442000581a12e44000801a12506000c81a11bc6000c01a118c2000501a1094a001481a10642000481a10004000881a0f6c6000d81a0e10e001d81a0dac4000801a0d7c2000481a0ce86000c81a0c844000981a0bf06000c81a0b288001181a0ac44000801a0a306000c01a09fc2000581a08d4c001981a083c6000c81a07d84000881a06192002681a04b8e001d81a04544000801a03bc6000d81a03286000d81a02f42000481a025c6000c81a01c86000d81a01604000801a01302000481a0034a001681a000020004819ff04a0015819fed020004819fe386000d819fdd440008819fd0880011819fc706000d019fc0c40008819fbd820004819fadca0015819fa1080011019f9786000d819f91040009819f8e020004819f8446000d819f7e040008819f61520026819f5e020005819f5486000d019f414c0019819f3786000d819f1dd00022819f1446000d819ef7520027019eed86000d019ee0880011819ed08a0015019ecd420005819eb3500022819eb0020005819e96100022819e92c20005819e828a0015019e75880012819e6f040008819e6bc20005019e65440009819e5b46000d819e448e001e019e20960030819e13480012819e0946000d819e02c40009819df906000d819debc80011819ddb4a0016819dd146000e819dce020004819dc7440009819db04e001f819da646000d019d9c46000d819d95840009019d88480012819d77ca0016819d6a480012819d45960031819d42420004819d3846000e819d240c001b819d1a06000d019d1006000d019cf5100024819cf1c20005819ce0ca0016819ccc8c001b819cb4ce0020819cae040009019ca0880012819c99c40009819c8c480012819c8206000e019c7b440009019c7106000d819c6d820005819c66c40009819c5c86000e819c4ec80012819c4486000e819c3a46000d819c33840009819c2946000e819c25c20005819c14ca0017819c11420004019c0a440009819bdd9a003c819bd346000e819bcc440009019bc206000e819bbe820004019bb446000e019ba9c6000e819ba2c40009819b8e0c001c819b8a820005819b8046000e819b75c6000d819b59d00026819b4c080012819b4504000a819b41820004,0,⟨58122706024100,58122706025053,-772,-282325427,-282324473,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 32743 15900 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0xa0ad80503ea02816301406800a01b604fe23027e7b013ef1c09f5f604f962027baf013d6f409e9d604f0c40277f6013be0009dd4e04eba7027565013a96809d2f604e6660272150138edc09c5a004e25b0270098137e7409b9a804da7a026b9101358a809a87004d33c0268e08133f08099d8004cd3b0265d9813268c098e0e04c4ea02611e8130044097cd804bd52025cfc012e59c096f6604b5fa025a69812d0f80962a004adbc025691012afb009542c04a83c0253ce81296f40947b004a0a5024f59012782c093822049a12024b590125290091cac048d9f0244a38121c48090b2a048292024086011f7d808f2760477a1023b69811d4cc08e3d0046f670236db011ac9808d4920465e9023283011821808b9ae045af9022b97011512408a4a8044f5b02262a81120e8088a2c0442f60220f2010f1c408723204310b021756810b5f0085624042260020df38106a54082fd20413d502093981038fc0813e404058c01fefc00ff1ac07ef5c03f47401f96900fbe0807ca6603da4a01ec3400f525807a54a03c8a001e34700f00d007734003b51b01d70f00e9b700748c003976e01ca5d80e3188070d360370d801b51080d9ab406bf2803546501a22d80cdd68065c4c031f6e018d2080c3dcc05fbf002f7c20171e300b35900579a2000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 32744 (sp i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
noncomputable def b0 : Nat := (candidate : (by
  refine proposal (raw 0) ?v ?h
  case h => conv => rhs; whnf))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
noncomputable def b1 : Nat := (candidate : (by
  refine proposal (raw 1) ?v ?h
  case h => conv => rhs; whnf))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
noncomputable def b2 : Nat := (candidate : (by
  refine proposal (raw 2) ?v ?h
  case h => conv => rhs; whnf))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
noncomputable def b3 : Nat := (candidate : (by
  refine proposal (raw 3) ?v ?h
  case h => conv => rhs; whnf))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
noncomputable def b4 : Nat := (candidate : (by
  refine proposal (raw 4) ?v ?h
  case h => conv => rhs; whnf))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
noncomputable def b5 : Nat := (candidate : (by
  refine proposal (raw 5) ?v ?h
  case h => conv => rhs; whnf))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
noncomputable def w0 : {v : Nat // v = glue 32744 0 0 [(b0,0),(b1,12385),(b2,19275),(b3,23976),(b4,27593),(b5,30543)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 32744 (word i)
noncomputable def thWf (i : Nat) := high 32744 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 29039166402354558450 s3 15900 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 32743 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 32744 * sg i else 32743+1-32744) (sA i) (sB i) (sp i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chk0 : test 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chk1 : test 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chk2 : test 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chk3 : test 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chk4 : test 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chk5 : test 5 = true := by decide +kernel
end PrimeAP.Th101

noncomputable section
namespace PrimeAP.ThrQ101
open CutSound.PagesQ9 PrimeAP.Th101

def P : Plan := ⟨15900,439333,32743,32744,1⟩
def seed128 : Nat := 340303769000677371494081938454423506498
theorem unit128 : EdgeG.Covers 128 15900 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7840000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999985173490) (vN := 7840427410175) unit128 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chks : ∀ k < 6, Pilot.Thr.groupOk c P.N (tlWf (sg k)) (thWf (sg k))
    (gBase P (sg k)) (sA k) (sB k) (sp k) = true := by
  intro k hk
  interval_cases k
  · exact chk0
  · exact chk1
  · exact chk2
  · exact chk3
  · exact chk4
  · exact chk5
theorem topOk : EdgeG.edgeOk 128 seed128 476172 10144213175139 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 15900 476172 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 101 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 101 P 323 tlWf thWf :=
  ThrGen.o2_gen 101 P c 323 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ101
end
end

section
/-! Final interval checks for the cyclic group modulo 101. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 101 at mesh 15900. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue101

theorem cover : Edge.Covers 47700 1 (Edge.unit Pilot.Q101.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 101 (Cyclic.tab 101) SegCert.pm (SegCert.ck 101) Pilot.Q101.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 15900 1400013 1000000000 59803 269697 165213 0 2 179409 988500 :=
  SegCert.window 1000004604 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 101).nc).map
    (fun x => S1DigQ.rowI 101 ((Cyclic.tab 101).res.getD x 0))).Perm Pilot.Q101.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 101 Pilot.Q101.seed 1000000001 59803 27 179409 988500 269697 20
    Pilot.Q101.us Pilot.Q101.cfg Pilot.S101.s101 (Pilot.WordsP.hsOf Pilot.Q101.rs) (Pilot.Q101.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q101.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 101 47700 1000000001 59803 179409 988500 269697 20
    Pilot.Q101.cfg Pilot.S101.s101 (Pilot.WordsP.hsOf Pilot.Q101.rs) Pilot.S101.l101 :=
  (SegCert.contexts (lw := 2850) (Pilot.Q101.rs.map Prod.snd) cover Pilot.S101.ok101 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q101.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 101 47700 1000000001 27 Pilot.Q101.cfg Pilot.Q101.us Pilot.S101.s101 :=
  (SegCert.contexts (lw := 2850) (Pilot.Q101.rs.map Prod.snd) cover Pilot.S101.ok101 check rfl).2

end PrimeAP.Glue101
end

namespace PrimeAP.SplitB101
open Pilot.Nd101

theorem hG101 : Pilot.ChainH.cstU 50 30 352473 292671 232869 173068 113265 53464 (fun cu =>
    Pilot.CheckP.bodyGT 50 30 25 81 30 352472 292669 232866 173064 113260 53458 cu
      (Pilot.Q101.wr 1) (Pilot.Q101.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q101.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB101

namespace PrimeAP.SplitRec101
open Pilot.Nd101

theorem plan : SplitRec.Plan Pilot.Check95.p101 pP 50 32749 3000 2700 30 27 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 3000 50 30 32749 pP.cs
    (SplitRecC2.obGs 50 30 25 292671 81 30 352472 292669 232866 173064 113260 53458 352473 232869 173068 113265 53464 (Pilot.Q101.wr 1) (Pilot.Q101.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 98259800 xGL4.val) (Pilot.CheckP.fldAt 0 98259800 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 2700 50 27 32749 pP.cs
    (SplitRecC2.obRt 1 50 27 352473 292671 232869 173068 113265 53464 true false false (Pilot.Q101.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88435100 xR1L4.val) (Pilot.CheckP.fldAt 0 88435100 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec101 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 101 Pilot.Check95.p101 (Cyclic.tab 101) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p101 (Pilot.Check95.p101.outs Pilot.Q101.o101) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 101).J,
        NdG.RecP Pilot.Check95.p101 Pilot.Q101.o101 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q101.wr 1).A) (B := (Pilot.Q101.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec101

noncomputable section
open CutSound

namespace PrimeAP.Inst101G

def D101 : CutSound.PDesc.PDesc :=
  ⟨15900, 1400013, 59803, 269697, 165213, 0, 2, 179409, 988500, 50, 30, 9, 27, 9, 27, 81, 25, 2850,
   352473, 292671, 232869, 173068, 113265, 53464, 352472, 292669, 232866, 173064, 113260, 53458, 2700, 3000⟩

abbrev Box101 := WordPair.Box D101 Pilot.Q101.o101

theorem layout101 : WordPair.Layout 101 D101 Pilot.Check95.p101 Pilot.Q101.o101
    true false false false false true Pilot.Fw101.f0.val Pilot.Fw101.f1.val Pilot.Fw101.fT.val where
  allowed := by decide +kernel
  half := rfl
  num := by constructor <;> decide +kernel
  ctx := by constructor <;> rfl
  tab := rfl
  slot := by decide +kernel
  pos := rfl
  lb := rfl
  w := rfl
  len := rfl
  neg := rfl
  outs0 := rfl
  outs1 := rfl
  eG := rfl
  eR := rfl
  eT := rfl
  lit := by constructor <;> decide +kernel
  link := by constructor <;> decide +kernel

theorem inputs101 : WordPair.Inputs D101 Pilot.Q101.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q101.rs) Pilot.S101.l101 1500
    Pilot.Fw101.f0.val Pilot.Fw101.f1.val Pilot.Fw101.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw101.f0.property
  hF1 := Pilot.Fw101.f1.property
  hFT := Pilot.Fw101.fT.property

theorem lowCert101_of (hn : PrimeAP.BridgeP.NodeSoundP 7840000000000 Pilot.Check95.p101 Pilot.Q101.o101 323)
    (B : Box101) : PrimeAP.LowCert 7840000000000 101 :=
  WordPair.lowCert layout101 inputs101 Glue101.WC Glue101.TC Glue101.FC Glue101.T Glue101.perm
    rfl rfl (LongCert.mono LongQ101.longCert (by decide)) hn B

end PrimeAP.Inst101G

end

/-! Packed node certificates for modulus 101, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst101N
open NodeCert Pilot.Nd101 Pilot.Q101 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 101, XsP, R1P, ThrQ101.P, Th101.tlWf, Th101.thWf, pairs 50⟩
def u0 : {_u : Unit // NodePack.verify data 13 (NodePack.atJob data 13 0) = true} := ⟨(), by decide +kernel⟩
def u1 : {_u : Unit // NodePack.verify data 13 (NodePack.atJob data 13 1) = true} := ⟨(), by decide +kernel⟩
def u2 : {_u : Unit // NodePack.verify data 13 (NodePack.atJob data 13 2) = true} := ⟨(), by decide +kernel⟩
def u3 : {_u : Unit // NodePack.verify data 13 (NodePack.atJob data 13 3) = true} := ⟨(), by decide +kernel⟩
def u4 : {_u : Unit // NodePack.verify data 13 (NodePack.atJob data 13 4) = true} := ⟨(), by decide +kernel⟩
def u5 : {_u : Unit // NodePack.verify data 13 (NodePack.atJob data 13 5) = true} := ⟨(), by decide +kernel⟩
def u6 : {_u : Unit // NodePack.verify data 13 (NodePack.atJob data 13 6) = true} := ⟨(), by decide +kernel⟩
def u7 : {_u : Unit // NodePack.verify data 13 (NodePack.atJob data 13 7) = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem ran : NodePack.Run data 13 0 (jobs (NodePack.metaRows data 13)).length := by
  have hr := (NodePack.join (NodePack.join (NodePack.join (NodePack.one u0.property) (NodePack.one u1.property))
    (NodePack.join (NodePack.one u2.property) (NodePack.one u3.property)))
    (NodePack.join (NodePack.join (NodePack.one u4.property) (NodePack.one u5.property))
    (NodePack.join (NodePack.one u6.property) (NodePack.one u7.property))))
  rw [show (jobs (NodePack.metaRows data 13)).length = 8 by decide +kernel]
  exact hr

set_option maxHeartbeats 4000000 in
theorem C101 : NdG.NdCtx 101 p101 (Cyclic.tab 101) pP ThrQ101.P 17 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p101 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 13) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p101.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p101.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o101.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p101.hs)
    [NdRec1G.RB p101 o101 (Cyclic.tab 101) 0, NdRec1G.RB p101 o101 (Cyclic.tab 101) 1] :=
  NdRec1G.box_of (p := p101) (o := o101) (t := Cyclic.tab 101) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o101).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o101).trans (wa 2))

theorem nodeSound101_r {Kc KA : ℕ}
    (C : NdG.NdCtx 101 p101 (Cyclic.tab 101) pP ThrQ101.P Kc KA)
    (hrec : Recs data p101 o101) :
    BridgeP.NodeSoundP 7840000000000 p101 o101 323 :=
  NodePack.sound data 13 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ101.o1 ThrQ101.o2

end PrimeAP.Inst101N
end

namespace PrimeAP
theorem low101 : LowCert 7840000000000 101 :=
  Inst101G.lowCert101_of (Inst101N.nodeSound101_r Inst101N.C101
    (SplitRec101.hrec101 Inst101N.C101)) ⟨SplitB101.hG101, SplitB101.pos2⟩
end PrimeAP
end

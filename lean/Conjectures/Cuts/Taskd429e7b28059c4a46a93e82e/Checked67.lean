import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N67
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 67. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th67
open Pilot Threshold

def c : Thr.Cst := ⟨24090,665631,79231451422813825427686638367,5737802001315669820068247633920,44144787456000,281474976710656000000000,324,1000000000,66⟩
def s3 : Nat := 1461521860269172971050112445265713855512411044621
def jb : Nat := 1497670
def row : Nat → Block
  | 0 => ⟨0,0,18764,997,160,0x821de81200c8821da5080059821d510a0071821d40020016821d1e44002d821ceb860044821cda820017821c525000b5821c41020017821bda0c0089821b83ca0073821b72820018821b4fc4002e821b3e820017821ad60c008b821aa1860046821a49ca00758219ce0e00a58219754a007682196382001802192e06004882190a04002f8218d446004882188c480060821868440030821856020018821831c400318217fb4600488217b288006282177b8600498216b116010e82169e8200198216099000c68215f6c2001982154dd200e282151506004b8214dc06004c8214698c0099821409ca00808213f68200198213cfc400348213bc82001982139604003482135bc6004e8212d34e00b58212361000d28211e708006a82116fcc009f82110b8a0085821092cc00a182107e82001b821056440036821019460051820f615200f5820f23860053820ee5860052820ea7860053820e5448006f820debca008c820dd6c2001c820d584c00a8820cee4a008e820cd902001c820cae440039820bac580158820b96c2001d820b6b440039820b2a060058820a4e9401248209e00a009482099d460059820986c2001d820943c6005a82091704003c82090082001e8208bcc6005a82088fc4003c8207f08e00d48207c2c4003d82076708007a82073904003e8206dc88007b820696c6005d82066844003e82062246005e8205950c00bc82053688007e8204a78c00bf8204178c00c08203cf06006082039e84004182038642002082035584004182033d4200218202c2ca00a382022ecc00c58201e44600638201cb8200228201998400428201358800868200ea0600648200b784004482009e02002182006b44004481ffb8ce00ee81ff380a00ac81fe4e12013881fde508008c81fd9606006981fd4686006a81fb7da2026281fb2b86006d81fb1042002481fa6b0c00dc81fa33c4004a81fa1802002581f9e044004b81f98c86006f81f97082002681f91c46007081f8e3c4004b81f8c782002681f7c712015681f7370a00c081f6888c00e981f630c6007581f61342002781f5bac6007681f56206007681f52684005081f4730c00ef81f3fa4800a181f39f06007981f34386007b81f2a9ca00cc81f22e0800a681f1920a00d081f17282002981f0161601d181efb5c6008181ef54c6008181eed30800ad81ee7106008381ee0e86008381edcc84005881edab42002c81ed6904005981ec3b52019281ebd586008781ebb382002e81eb088a00e481eae602002e81ea390a00e781e9d046008b81e9ad42002f81e8fd4a00eb81e8d9c2002f81e86f06008e81e82784005f81e74f8c00d9,0,⟨122431020799434,122431020799587,-152,-65894919,-65894765,154⟩⟩
  | 1 => ⟨0,18764,29289,2179,160,0x823d4982000e823d13ca0047823d0902000f823cc88c0056823cb2c4001d023c9286002b823c71c6002b823c6702000f823c4686002b823c30c4001d823c1006002c823bef46002c823bce86002b823bc382000f823b299c00cd823ae70c0059823adc02000f823ac5c4001d823abac2000f023a56520086823a4004001e823a1348003b8239fcc4001e8239cfc8003c8239ae06002d82396a0c005b82395384001e82393186002d8238ed0c005b8238e1c200108238cac4001e0238415800b8823835c2000f0237fc0a004d8237d946002e8237cdc20010823793ca004d82371f54009b8236fc06002f8236e484001f82369e0c005f82367a86002f02364b48003f823633c4001f8236044800408235ec84001f8235990e007082358104002082355108003f8235150a005182350902001082345f9c00e282345342001082342ec6003182340a0600308233f184002182339bce0073823351cc00628233140a00538232e28800428232bd060031823297c600328232594a00548232270800420231dbcc00658231b5c6003282319c840022823176860033823143c8004482311d8600328231040400228230aa8e0078823043d00089823036c2001182301d040022822ff6460034822fe9420011822f9b4c0068022f81440023822f5a460034822efe8e007a822ee4440023822eaf880047822e6d8a0058822e60420011822e1e0a0059822df6060035822de8c20012822dce040023822d98c80048822d70860035822d55840024822d48020012822d2d440024822d04c60036822cdc460036822ca6080048822c8ac40024822c7d420013822c394a005a822bd94e0080022b948a005c822b86c20012822b6b440025822b3408004a822ac4d00094822ab6c20012822a630c00708229c85600cf82299dc6003882298f82001382296506003982294884002602293a42001382290f8600398228c80a005f8228469200ad0227efcc0074822789ce008782276cc40027822740c6003b82270608004e8226adcc007682268146003b822663c400288225fb8e008a8225cec6003c8225a206003c822547cc007882251a86003d8224fc4400288224cec6003c8224bfc200158224a1440028822473c6003d822408ce008f8223da86003d8223bbc4002982238d86003e82237e02001482234fc6003e8222a49600e4822295020015822236cc007e82221744002a8221e806003f8221b886003f0221a882001582217906004082215944002a8221494200168220c95000aa822089080056822068c4002b822058820015821fd6d000ad821f95c80057821f64860042821f43c4002b821e7e180108,0,⟨92619909336700,92619909337013,-310,-149631793,-149631479,314⟩⟩
  | 2 => ⟨0,29289,36495,3373,160,0x82526882000b825208d8007f8251f8c400158251f0c2000b8251e0c400158251c8c600218251908e004a8251684a003682516042000b8251179200618250ff4600200250ef0400168250e6c2000b8250d68400158250be46002102508d4c0041825074c6002182506cc2000b82503b8c00410250128a003782500a42000b824ff1c60021824fa7920063824f7e0a0037824f65460021824f4408002c024f2b060021824f1a840017824f1202000b024ef9060021824ee8440016024e94d40070824e6aca0038824e4908002d824e2fc60022824e058a0038824dfd02000b824dd2ca0039824dca42000b824db0c60022824d864a0039824d7dc2000b824d530a0039824d4a82000b824d1fca0039824d1702000c824cfd860022824cd28a0039024c9ecc0045024c9602000c024c84c40017824c6b060022024c51060023824c1d0c0045824c1442000c824c02c40017824bc5ce0051824bab860023824b9a040018824b9142000b824b4b50005e824b164c0046824afc060024824af302000b824abe0c0047824aa3860024824a5c50005f824a41860023824a3882000c8249d65600838249bb4600248249b242000c82499746002482497c46002482496a44001882496142000c82492acc00498248c716008582486b94007a8248594400188248224c004a82481902000c8247fd8600258247eb0400188247e1c2000c8247c60600258247b3840019024797c600258247604c004a82473b0800328247284400190247030800328246e70600258246b84a003e8246aec2000d82469c04001982465a0e005802463dc6002582462b04001a82462182000c8245cc5200728245af86002682459c840019824559ce005a82452a0a003f82452042000d02450d04001a82450382000d82449996008d82447c86002782445f86002682443888003402441b86002782440804001a8243e10800348243cd84001a8243b006002782436b8e005c824357c4001a82434e02000d824312cc004f8242c39000698242a5c6002882428806002882426008003582424246002882422e44001b8242100600280241e80800358241c9c600288241978a004482418d82000d82415b0a0043024150c2000e82411e0a004382411402000e8240e10a00448240c28600298240b842000d82409986002982408504001b82407b02000e8240478a0044824028c6002a823feb0c0052823fc1880037823f4f560098823f4502000e823f3004001c823f2582000e823f10c4001c823ee6c80038823e92d00070023e8842000e823e2952007f823e0986002a023dd44a0047823db486002a823da9c2000f823d54500072,0,⟨78329704726984,78329704727457,-448,-228577134,-228576660,474⟩⟩
  | 3 => ⟨0,36495,42000,4549,160,0x82627e86001982625eca002a826245880022826238c40011826225c600190261ff8c00338261f90200098261d94a002a8261d2c200098261c60400118261bfc200088261b2c4001182619fc6001a8261994200090261860600198261660a002b026138ce003c8260fed2004e8260de8a002b8260c48800228260b78400118260a406001a82609086001a82603bda007182602ec4001282601b46001a826014820009825fed4c0034825fe0440012825fd9820008825f9e52004f825f91440012825f8a820009825f76c6001a025f55ca002c025f4f020009825f2e0a002c825f1a06001b825f13820009825f06440011825ef246001b025eeb820009825eca4a002c825ec3820009825eb6440012825ea246001b825e87880023825e7346001b825e5f46001b825e4b06001b025decdc007d825de6020009825dd8840012825da94e0040825d874a002d025d5e8c0036825d57c20009825d4346001c825d2ec6001b825cf8500049825cf1420009825cdcc6001b825cb38c0037025c914a002e825c610e0040825c53440013825c4c420009825c3e840012825c00520053825bd68c0038825bba880025025ba5c6001c825b97c40012825b7bc80026825b6dc40012825b3cce0042825b27c6001c025b12c6001c025ad3520054825ac5440013825ab006001c825a9ac6001d825a8586001c825a7e82000a825a540c0038825a3e86001d825a308400130259fe8e00428259f04400138259d38800268259a8cc003a025984ca003082596f46001c82596802000a8259440a003082593cc2000a82592706001c825918c4001482590306001d8258ed46001d8258ba8e00438258ac0400148258a48200098258804a003182586a46001d82584d08002782583746001d82582884001482582142000a8257f54c003a8257d08a00318257ba46001e0257a446001d825786c8002882575a4c003b82574406001e82571eca003102571782000a0256d49200598256af0a00320256820c003c82567a82000a82566b84001482563e8c003c82563702000a82562046001e825611440015825609c2000a8255fa84001482559fd8007982558148002802557204001582553cce004782552d84001482551686001f82550f02000a0254ff8400148254c9ce004882549bcc003e02548c44001482546d88002982545646001f82542f8a0034025427c2000a82541844001582540106001f8253f942000a8253e1c6001f8253d24400158253ca82000b82538c10005382534592005e02533dc2000a82532e0400158253168600208252f6c8002a8252b7d000548252a006002002529802000a8252704a0035,0,⟨69559273189502,69559273190135,-570,-301548542,-301547908,634⟩⟩
  | 4 => ⟨0,42000,46423,5717,160,0x826f76460015826f66860015826f3c500039826f2748001c826f1cc4000e826f17420007826f0cc4000e826ed7d40047826ebd4a0023826eb7c20007826e9d4a0024826e97c20007826e6d500039826e67c20007026e4d0a0024826e278e0032826e1cc4000e026e17820007826df74c002b826ddc4a0024826dcc460016826dc6c20007826dabca0024826da6820007826d8b4a0024826d7b060016026d6ac60015826d5a860016826d55420007826d45060016026d3a04000f826d198c002b826ce8520041826cc78c002c826cb1c8001d826c80520042826c7544000f826c64c60016826c5f420007826c4ec60016026c3e460016826c3344000f826c2dc20007826c22c4000f026bfc0e0033826bf104000f026beb820008826bdac60016026b98580059026b8d04000e826b87820008826b6bca0025826b5548001e826b4a44000f826b17d20043826b12420007026af64a0026026adfc8001e826ad484000f826ac3860016026a9c4e0035826a800a0025826a6948001e826a4d0a0026826a3c060017826a2b060017826a1a060016826a14420008826a034600178269e6ca00258269d5c600178269bec8001f8269adc600170269a244000f82699c82000702699104001082698b82000782696eca00278269690200078269468c002e02693b04000f826929c60017826918860018826912c200078269018600178268f04600178268d34a002782689f12004582688808001f82687c44001082686ac6001782685388001f826847c400108268420200078267fc18005e8267deca00270267d8c200080267cd04000f8267bb8600188267a408001f8267868a00288267808200078267630a002882674b88001f8267280c003082670a4a00278267048200088266e6ca00280266e0c200088266d4c4000f8266c30600180266ab48002082669946001882668746001882667b84001082666986001882665188002082661b92004882660f8400100265d95200488265d34200088265c10600180265b504001002659cc8002102657e8a002882656c460018826541ce003982651d4c00318265110400100264fec600188264d40e00398264c18600190264b54400100264af0200088264908a002982648a42000882646b8a002a826465420008826452c6001882644684001182643406001982642dc2000882641b46001882640f0400118263e9cc00328263d74600188263be4800218263abc60019826399060019826379ca002a826360c8002182635444001102634e02000802632eca002a8262f652004b8262e38600198262dd0200098262d08400110262a44e003a82629186001a,0,⟨63409278584403,63409278585196,-682,-370708102,-370707308,794⟩⟩
  | 5 => ⟨0,46423,49783,6869,144,0x2795e01000182793dce002a827934c4000d82793002000682792704000c8279194600128278f90e002b0278efc4000c8278dd4800198278c1cc00258278b3c600128278a606001302789806001282786e92003882786544000c02785746001382781f98004a82781ac2000782781184000c0278038600138277f58600120277f0c200060277d98a00208277d4c200068277cb84000c8277bd46001382779c8e002c82779344000c02778e82000782778046001282777704000d827768c6001382775608001982774c84000c02773e860013027739c2000782771d8c002582770f460013827705c4000d8276db5200398276ba0e002c8276b084000d0276a246001382769406001382768f420006827680c6001382767286001382766904000d82764c4c002682764782000682762fca002082762ac2000782761c86001382761304000d8275ffc800198275f14600130275e7c4000d8275e30200078275caca00208275b78800190275a946001482759f84000d82759ac2000682758c46001382758284000d82755712003a8275520200078275438600130275268c00278275180600138274f11000348274e24600148274b692003a0274a7c6001402749448001a02748586001482747bc4000d027476c2000682744f90003582744a82000682742350003582741e4200068274058a00210273f1c8001a8273e804000e8273e30200068273ca4a00218273a78e002e02737116004982735d08001b82734e06001482734404000d82733506001482732108001b8273080a00218272f90600148272f40200078272ea04000d8272c70e002f8272b7c600140272a8c6001482729ec4000e02728f8600148272714c002882725d08001b82722596004a8272204200078272110600148271f2cc00298271e38600140271d40600150271ab5000368271a642000782718cca002282716e0c002982714a0e003082713fc4000d02712b48001c82712104000d82710c88001c8270fd0600150270f2c4000d0270e34600158270de0200078270d3c4000e8270c44600148270af88001c8270a006001582709086001482708604000e8270768600158270714200078270574a0022827052420007027047c4000e8270041a005b826ff4460014826fe9c4000e826fd508001c026fc5460015026fb5860015826fab04000e826f8b8c002a826f86420007,0,⟨58842248884991,58842248885944,-784,-435191496,-435190542,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 49782 24090 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0xf371407994003cbc281e57200f293c07908003c75b81e33b00f177007894d03c31f01e0f1c0f0510077c3d03bd7b01de94c0ef21407747f03b99781dca180ee268076c8803b49301da1dc0ece3207666903b17981d89040ebc12075a7803aab381d4fc00ea1f8074f8003a6a001d28ec0e916807466703a20a81d03d80e7a020739cd039adf81cc9d40e5ff0072e4b03949b81ca1700e4b8e07232c0390b601c822c0e38340716af038ae281c4fbc0e2250070e5a0386b481c2a440e0f660702d9037ff281bfba00df7d406f8e30379e301bc2a40dce3606e607036fb981b70680db3b206d54903697c81b39300d8e4606c4b50361be01b04180d781406b83e035ad701ac7300d60fa06a9dd03544201a86cc0d383e06994b0349c581a3ca00d18620687b003418e019f38c0cf0420674ea0339a5019ac240ccbee0659c3032b1701951780ca16e06438a031cde018deec0c675e062d810315b4818942c0c3d0e0617dc03063101828200c05b405fdf702fdbe817d9e00bcdb405d65302e9bc81736b80b957a05bb8f02dc36016bb300b49aa059dfd02c9b301621980b094605710602b67781581280aaf120536900296318149ca40a38ce0516de0285bb013cca409beea04d183025d9b812cd7c091108047f1b02306a010fba8084b9a000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 49783 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 49783 0 0 [(b0,0),(b1,18764),(b2,29289),(b3,36495),(b4,42000),(b5,46423)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 49783 (word i)
noncomputable def thWf (i : Nat) := high 49783 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 19263605435225301150 s3 24090 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 49782 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 49783 * sg i else 49782+1-49783) (sA i) (sB i) (sp i)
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
end PrimeAP.Th67

noncomputable section
namespace PrimeAP.ThrQ67
open CutSound.PagesQ9 PrimeAP.Th67

def P : Plan := ⟨24090,665631,49782,49783,1⟩
def seed128 : Nat := 340296492675598048508567324724606620498
theorem unit128 : EdgeG.Covers 128 24090 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7897000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999987601459) (vN := 7897041724156) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 719509 9360673862425 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 24090 719509 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 67 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 67 P 324 tlWf thWf :=
  ThrGen.o2_gen 67 P c 324 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ67
end
end

section
/-! Final interval checks for the cyclic group modulo 67. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 67 at mesh 24090. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue67

theorem cover : Edge.Covers 72270 1 (Edge.unit Pilot.Q67.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 67 (Cyclic.tab 67) SegCert.pm (SegCert.ck 67) Pilot.Q67.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 24090 1400024 1000000000 90607 408617 250314 0 1 271821 1497671 :=
  SegCert.window 1000007998 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 67).nc).map
    (fun x => S1DigQ.rowI 67 ((Cyclic.tab 67).res.getD x 0))).Perm Pilot.Q67.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 67 Pilot.Q67.seed 1000000001 90607 27 271821 1497671 408617 20
    Pilot.Q67.us Pilot.Q67.cfg Pilot.S67.s67 (Pilot.WordsP.hsOf Pilot.Q67.rs) (Pilot.Q67.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q67.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 67 72270 1000000001 90607 271821 1497671 408617 20
    Pilot.Q67.cfg Pilot.S67.s67 (Pilot.WordsP.hsOf Pilot.Q67.rs) Pilot.S67.l67 :=
  (SegCert.contexts (lw := 1848) (Pilot.Q67.rs.map Prod.snd) cover Pilot.S67.ok67 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q67.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 67 72270 1000000001 27 Pilot.Q67.cfg Pilot.Q67.us Pilot.S67.s67 :=
  (SegCert.contexts (lw := 1848) (Pilot.Q67.rs.map Prod.snd) cover Pilot.S67.ok67 check rfl).2

end PrimeAP.Glue67
end

namespace PrimeAP.SplitB67
open Pilot.Nd67

theorem hG67 : Pilot.ChainH.cstU 33 29 534202 443596 352990 262385 171778 81173 (fun cu =>
    Pilot.CheckP.bodyGT 33 29 25 81 29 534201 443594 352987 262381 171773 81167 cu
      (Pilot.Q67.wr 1) (Pilot.Q67.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q67.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB67

namespace PrimeAP.SplitRec67
open Pilot.Nd67

theorem plan : SplitRec.Plan Pilot.Check95.p67 pP 33 49788 1914 1782 29 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 1914 33 29 49788 pP.cs
    (SplitRecC2.obGs 33 29 25 443596 81 29 534201 443594 352987 262381 171773 81167 534202 352990 262385 171778 81173 (Pilot.Q67.wr 1) (Pilot.Q67.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 95302680 xGL4.val) (Pilot.CheckP.fldAt 0 95302680 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 1782 33 27 49788 pP.cs
    (SplitRecC2.obRt 1 33 27 534202 443596 352990 262385 171778 81173 true true false (Pilot.Q67.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88730664 xR1L4.val) (Pilot.CheckP.fldAt 0 88730664 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec67 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 67 Pilot.Check95.p67 (Cyclic.tab 67) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p67 (Pilot.Check95.p67.outs Pilot.Q67.o67) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 67).J,
        NdG.RecP Pilot.Check95.p67 Pilot.Q67.o67 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q67.wr 1).A) (B := (Pilot.Q67.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec67

noncomputable section
open CutSound

namespace PrimeAP.Inst67G

def D67 : CutSound.PDesc.PDesc :=
  ⟨24090, 1400024, 90607, 408617, 250314, 0, 1, 271821, 1497671, 33, 29, 9, 27, 9, 27, 81, 25, 1848,
   534202, 443596, 352990, 262385, 171778, 81173, 534201, 443594, 352987, 262381, 171773, 81167, 1782, 1914⟩

abbrev Box67 := WordPair.Box D67 Pilot.Q67.o67

theorem layout67 : WordPair.Layout 67 D67 Pilot.Check95.p67 Pilot.Q67.o67
    false true true false true true Pilot.Fw67.f0.val Pilot.Fw67.f1.val Pilot.Fw67.fT.val where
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

theorem inputs67 : WordPair.Inputs D67 Pilot.Q67.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q67.rs) Pilot.S67.l67 957
    Pilot.Fw67.f0.val Pilot.Fw67.f1.val Pilot.Fw67.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw67.f0.property
  hF1 := Pilot.Fw67.f1.property
  hFT := Pilot.Fw67.fT.property

theorem lowCert67_of (hn : PrimeAP.BridgeP.NodeSoundP 7897000000000 Pilot.Check95.p67 Pilot.Q67.o67 324)
    (B : Box67) : PrimeAP.LowCert 7897000000000 67 :=
  WordPair.lowCert layout67 inputs67 Glue67.WC Glue67.TC Glue67.FC Glue67.T Glue67.perm
    rfl rfl (LongCert.mono LongQ67.longCert (by decide)) hn B

end PrimeAP.Inst67G

end

/-! Packed node certificates for modulus 67, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst67N
open NodeCert Pilot.Nd67 Pilot.Q67 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 67, XsP, R1P, ThrQ67.P, Th67.tlWf, Th67.thWf, pairs 33⟩
def u0 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 0) = true} := ⟨(), by decide +kernel⟩
def u1 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 1) = true} := ⟨(), by decide +kernel⟩
def u2 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 2) = true} := ⟨(), by decide +kernel⟩
def u3 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 3) = true} := ⟨(), by decide +kernel⟩
def u4 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 4) = true} := ⟨(), by decide +kernel⟩
def u5 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 5) = true} := ⟨(), by decide +kernel⟩
def u6 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 6) = true} := ⟨(), by decide +kernel⟩
def u7 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 7) = true} := ⟨(), by decide +kernel⟩
def u8 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 8) = true} := ⟨(), by decide +kernel⟩
def u9 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 9) = true} := ⟨(), by decide +kernel⟩
def u10 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 10) = true} := ⟨(), by decide +kernel⟩
def u11 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 11) = true} := ⟨(), by decide +kernel⟩
def u12 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 12) = true} := ⟨(), by decide +kernel⟩
def u13 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 13) = true} := ⟨(), by decide +kernel⟩
def u14 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 14) = true} := ⟨(), by decide +kernel⟩
def u15 : {_u : Unit // NodePack.verify data 9 (NodePack.atJob data 9 15) = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem ran : NodePack.Run data 9 0 (jobs (NodePack.metaRows data 9)).length := by
  have hr := (NodePack.join (NodePack.join (NodePack.join (NodePack.join (NodePack.one u0.property) (NodePack.one u1.property)) (NodePack.join (NodePack.one u2.property) (NodePack.one u3.property)))
    (NodePack.join (NodePack.join (NodePack.one u4.property) (NodePack.one u5.property)) (NodePack.join (NodePack.one u6.property) (NodePack.one u7.property))))
    (NodePack.join (NodePack.join (NodePack.join (NodePack.one u8.property) (NodePack.one u9.property)) (NodePack.join (NodePack.one u10.property) (NodePack.one u11.property)))
    (NodePack.join (NodePack.join (NodePack.one u12.property) (NodePack.one u13.property)) (NodePack.join (NodePack.one u14.property) (NodePack.one u15.property)))))
  rw [show (jobs (NodePack.metaRows data 9)).length = 16 by decide +kernel]
  exact hr

set_option maxHeartbeats 4000000 in
theorem C67 : NdG.NdCtx 67 p67 (Cyclic.tab 67) pP ThrQ67.P 11 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p67 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 9) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p67.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p67.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o67.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p67.hs)
    [NdRec1G.RB p67 o67 (Cyclic.tab 67) 0, NdRec1G.RB p67 o67 (Cyclic.tab 67) 1] :=
  NdRec1G.box_of (p := p67) (o := o67) (t := Cyclic.tab 67) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o67).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o67).trans (wa 2))

theorem nodeSound67_r {Kc KA : ℕ}
    (C : NdG.NdCtx 67 p67 (Cyclic.tab 67) pP ThrQ67.P Kc KA)
    (hrec : Recs data p67 o67) :
    BridgeP.NodeSoundP 7897000000000 p67 o67 324 :=
  NodePack.sound data 9 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ67.o1 ThrQ67.o2

end PrimeAP.Inst67N
end

namespace PrimeAP
theorem low67 : LowCert 7897000000000 67 :=
  Inst67G.lowCert67_of (Inst67N.nodeSound67_r Inst67N.C67
    (SplitRec67.hrec67 Inst67N.C67)) ⟨SplitB67.hG67, SplitB67.pos2⟩
end PrimeAP
end

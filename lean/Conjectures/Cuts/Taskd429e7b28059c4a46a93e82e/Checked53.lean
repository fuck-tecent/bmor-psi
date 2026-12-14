import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N53
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 53. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th53
open Pilot Threshold

def c : Thr.Cst := ⟨30575,844818,79230753829331050102633158998,4538858299548216424830106337280,44144787456000,281474976710656000000000,329,1000000000,52⟩
def s3 : Nat := 1461517570932474106130986591455403435699114751529
def jb : Nat := 1900841
def row : Nat → Block
  | 0 => ⟨0,0,23815,997,160,0x82afc99200fe82af7488007182af09ca008f82aef442001c82aec984003982ae8906005682ae7382001d82adc69000e782adb0c2001d82ad2e0c00ae82acc08a009282acaa82001d82ac7e84003b82ac6882001d82abe3cc00b182aba146005982ab31ca009482aa950e00d282aa244a009682aa0d82001e02a9c986005b82a99c44003c82a957c6005b82a8fc88007a82a8ce84003d82a8b7c2001f82a889c4003d82a84486005c82a7e808007c82a7a286005d82a6a156015682a689c2002082a5ccd000fc82a5b502002082a4de52011e82a49646006082a44e06006082a3bccc00c282a3430a00a282a32a82002182a2f9c4004182a2e142002182a2b004004182a26646006282a1b90e00e782a0f190010a82a08d480086829ff5cc00ca829f76ca00a9829edd8c00cd829ec3c20022829e90840045829e43060067829d59d20137829d0b460068829cbcc60069829c6dc60069829c0448008d829b7f8a00b1829b64c20024829ac48c00d6829a3dca00b3829a22c200248299ecc400488298a55801b5829889c20024829852c4004a8297ffc6006e8296e954017482965cca00bb8296080600718295ebc20026829596c6007182955dc4004c8295414200268294eb8600738294b204004c8293e84e010d8293ae44004e829339c8009b8292ff44004e829289c8009c8292318600768291f644004f82919d4600778290ea4c00ee8290720800a1828fbccc00f2828f05cc00f3828eaa06007b828e6c840052828e4d820029828e0fc40052828df0c2002a828d558a00cf828c99cc00fa828c3b46007e828c1b82002a828bdc440055828b5d4800a9828afd460080828abd440056828a9d02002a828a5cc4005682897a0e012e8288d6ca00da8287add2018c8287288800b28286c406008682865f46008682841b2203068283b346008a82839082002f8282becc011782827884005e82825542002f82820ec4005e8281a446008e828180c2002f828115c6008f8280ce44005f8280aa420030827f64d201b2827eae0a00f4827dd08c0127827d61060095827d3bc20031827ccb860096827c5ac60096827c0f440065827b2b4c0130827a920800cc827a1e86009b8279aa46009b8278e74a010482784a0800d18277840a010882775c4200358275a1d6024e8275278600a38274ac8600a4827407c800dc82738b4600a682730e4600a68272ba84007082729082003882723c4400708270bd9201ff82703c4600ac82701142003a826f380a0121826f0c42003a826e30ca0125826dabc600b1826d7f82003c826ca00a012a826c7302003c826beb8600b4826b90c40079826a7e8c0113,0,⟨123540750361234,123540750361387,-152,-83655237,-83655083,154⟩⟩
  | 1 => ⟨0,23815,37337,2179,160,0x82d817c2001282d7ab50009182d79d82001282d7598a005b82d74bc2001282d6f9cc006d82d6de44002502d6b546003782d68c06003782d67e02001282d654c6003782d63904002582d60fc6003882d5e606003782d5bc86003882d5ae82001282d4eb1c010582d496cc007082d488c2001382d46c84002582d45e82001382d3c2d600d082d389c8004c82d36d44002682d33448004c82d30946003982d2b34c007382d29684002682d26b46003a82d2148c007382d20642001482d1e944002602d1838e008802d13a8a006182d12c02001482d0b690009c82d0a802001482d05e4a006282cfca5400c582cf9dc6003c82cf8004002782cf268c007882cef986003c02cebd88005082ce9f84002882ce6348005082ce4504002882cddb0e008d82cdbcc4002982cd7fc8005182cd338a006682cd2442001482cc4d5c011f82cc3dc2001582cc0f46003d82cbe0c6003e82cbc1c4002a82cb54ce009182caf70c007d82caa88a006982ca6988005482ca3a46003f82ca0ac6003f82c9bb8a006a02c98bc6003f82c97bc2001602c91c0c007f82c8ec06004082c8cc04002b82c89bc6004182c85b48005582c82ac6004182c80a84002b82c7990e009882c7165000ae82c70602001582c6e544002c82c6b406004282c6a382001682c640cc008402c61f84002c82c5ee06004282c5798e009b82c55844002c82c51588005a82c4c1ca006f82c4b0c2001782c45cca007082c42a06004382c41902001782c3f744002d82c3b348005b82c38046004482c35e44002d82c34d42001782c32b04002d82c2f7c6004582c2c446004582c27f88005b82c25d04002e82c24bc2001782c1f54a007482c17bce00a202c1244a007482c11302001782c0efc4002f82c0a9c8005e82c01c9000bc82c00b02001782bfa08c008e82bedc16010682bea606004882be9442001882be5e06004882be3a04003002be2802001882bdf1c6004982bd96ca007982bcf29200db82bc031a013f82bbde04003182bba646004b82bb5bc8006382baebcc009682bab346004b82ba8dc4003282ba09ce00b082b9d0c6004c82b997c6004c82b9254c009882b8ec06004d82b8c584003382b88c06004d82b878c2001a82b85204003382b81846004d82b7904e00b582b75606004e82b72ec4003482b6f446004f82b6e082001a82b6a5c6004e82b5cc96012282b5b882001a82b5410c00a082b51904003582b4dd06005082b4a0c6005082b45048006c82b427c4003682b41382001b82b3715000d882b31f88006d82b2f684003782b2e202001b82b23d9000db82b1eac8006f82b1ac86005382b18304003782b087d8014f,0,⟨93729638898500,93729638898813,-310,-189933963,-189933649,314⟩⟩
  | 2 => ⟨0,37337,46547,3391,160,0x82f2d090006b82f2b286002802f2a882000e82f2760a004382f26c02000d82f1f29800a282f1de44001b82f1d442000e82f1bfc4001b82f1a146002882f15a0e005f82f1270a004582f11cc2000d82f0c092007b82f0a186002902f08d04001c82f082c2000e82f06e04001b82f04f06002902f0110c005382eff206002a82efe782000d82efa94c005382ef6acc005482ef4b86002a82eeed52007d82eeb8ca004682ee9946002a82ee6f08003802ee4f86002b82ee3a44001c82ee2fc2000e02ee1006002a82edfac4001c02ed9094008e82ed5b4a004782ed3088003982ed1046002b82ecdaca004782ecd002000f82ec9a4a004782ec8f82000f82ec6f46002b82ec394a004882ec2e82000e82ebf84a004882ebed82000f82ebb70a004882ebac42000f82eb8b86002b82eb550a004902eb138c005802eaf286002b82ead1c6002c02eab0c6002c82ea6ecc005882ea63c2000f82ea4d84001d82ea004e006882e9dec6002c82e9c8c4001e82e9bd82000e82e96490007782e9218c005a82e8ffc6002c82e8f4c2000f02e8de44001e82e8b148003c82e88f86002d82e83550007882e81346002e82e80802000f82e78b1600a682e768c6002e82e75d82000f82e73b46002e82e71906002e82e70204001e82e6f682000f82e6b1cc005c82e632d600a902e5e1ce006c82e5bf06002f82e5a7c4001f82e561cc005d82e55602001082e53306002e82e51bc4002082e51002000f82e4ecc6002f82e4d544001f02e4b206002f82e46b8c005f82e43c48003e82e42484002082e3d1ce006f82e3964a004f82e38a42001082e37284002082e31ece006f02e2fb06003082e2e304002082e2d702001082e26ad2009082e24686003182e22e44002082e1d98e007182e19cca005182e19082001082e16c06003182e0e59600b382e0c0c6003182e09bc6003182e06a88004202e04586003282e02cc4002082dffb48004282dfe284002282dfbd46003182df660e007482df4d04002282df4082001082def58c006482de9110008682de6b46003382de4546003282de12c8004482ddecc6003282ddd384002282ddad46003302dd7a88004482dd5406003382dd144a005582dd0782001182dcc74a005602dcba82001182dc7a0a005682dc6d42001182dc2cca005682dc05c6003482dbf8c2001182dbd206003482dbb804002382dbab02001182db69ca005782db42c6003482daf44c006982dabfc8004682da2ed600c182da2182001182da0704002482d9f9c2001182d9df44002482d9aa48004782d93f90008e02d93242001282d8b99200a082d89146003602d84dca005a82d825460036,0,⟨79046432970516,79046432970989,-452,-293058407,-293057933,474⟩⟩
  | 3 => ⟨0,46547,53477,4583,160,0x830756c6001f83074ec2000b83073ec40015030706ce004b8306eec600208306d68600208306ae8a003683068e48002b83067e04001583066606002183062d4e004b830604ca00368305fcc2000b8305ec8400158305e482000b8305d44400168305bbc600208305b3c2000b03059b4600218305728a00360305394e004c8304efd200638304c68a00368304a5c8002c83049544001683047c86002103047442000b830463c400168303f85a00908303e7c400168303cec600218303c682000b8303948c0042830383c4001783037b82000b83033052006483031f84001683031742000b8302fe0600220302d44a00388302a1cc004383028886002283028002000b83026f440017830255c6002103024d82000c8302230a003883021ac2000b830209c400178301f04600228301ce48002d8301b4c6002283019b460022830181c600228301019e00ab8300f08400178300b44e00508300894a00390300558c004683004cc2000b830033060023830019060022030007c4001782ffd38c004682ffcb02000b82ffb0c6002382ff7c8c004602ff510a003a82ff13ce005282ff0244001782fef982000c82fee804001782fe98d2006982fe640c004782fe4088002f02fe2606002382fe1444001882fdf108002f82fddf44001882fda10e005382fd8646002402fd1b18008e82fd0944001882fcee46002482fcd346002482fcb846002482fcaf42000c82fc794c004882fc5e46002482fc4c44001802fc0d0e005582fbfac4001882fbd688003082fba00c004902fb728a003d82fb5706002482fb4dc2000c82fb204a003d82fb1702000c82fafb86002582fae944001982facdc6002482fab206002582fa718e005682fa5f44001982fa5602000c82fa27ca003e82fa0c06002582f9e6c8003182f9cb06002582f9b884001982f9af02000c82f9774c004b82f9488a003e82f92c86002502f91086002602f8f446002582f8eb02000d82f8b28c004b82f89646002682f8674a003e02f85dc2000d02f808d2007282f7d94a003f02f7a04c004c82f796c2000d82f783c4001982f74a8c004c82f74102000d82f72446002682f71104001a82f70782000d82f6f444001982f68118009a02f67742000d82f65a46002602f64704001a82f6034e005a82f5f004001a82f5d2c6002782f5c902000d82f57192007582f5370c004e02f52344001a82f4fc48003482f4dec6002782f4adca004202f4a3c2000d82f49004001a82f47286002882f468c2000d82f44b06002782f43744001b82f42d82000d82f3de50006a82f384d2007702f37ac2000d82f366c4001b82f348c6002882f320c80035,0,⟨70180336945146,70180336945779,-576,-387253346,-387252712,634⟩⟩
  | 4 => ⟨0,53477,59053,5749,160,0x317b046001b03179c46001a83178f0400128317670c003683176042000883174c46001b83173846001b8317029000478316e7c800248316da4400128316d3c200098316c644001283168314005a8316614a002d83165a8200098316388a002d831631c200090316094c00368315fbc400128315f4c200090315d30a002d8315a34e0040831595c400128315660e0040831543ca002d83152f46001b83152882000a8315064a002d8314ff4200098314dd0a002e8314c886001c0314b3c6001b83149f46001c83149842000983148386001b031475c4001383144c8c003783140e1200538313e48c00378313c8c8002683138a12005383137c44001383136746001c83136042000983134b46001c03133646001c83132844001283132142000a8313134400120312e24e00428312d44400130312cd4200098312b806001c03126a96006703126382000a03125584001383124e42000983122b0a002f83120ec800268312008400138311c09200558311b982000a0311960a002f03117988002683116b040013831155c6001d031123ce00428310ffca00308310e30800268310bf4a00308310a9c6001d83109406001d83107e86001d83107742000983106186001d83103d8a0030831027c6001d83100ac80027830ff506001d030fe6840013830fdf42000a030fd0c40013830fc982000a830fa50a0030830f9dc2000a830f720c003a030f63840014830f4d86001d830f37c6001d830f3042000a830f1a46001d830f0486001e830edfca0031830e9d920058830e80080027830e71440014830e5b46001d830e3dc80028830e2ec40013830e2782000a830dce980077830da94a0031030da1c2000a030d93040014830d7c86001e830d5ec80028830d398a0032830d3202000a830d0c8a0032830cee880028830cc18c003c830c9bca0032830c9442000a830c6e8a0032030c6702000a830c58040014830c4146001e030c23080029830c0c46001e830bf586001e830be6840015830bcf86001e830bb1480029830b6c92005b830b5d440014830b11140066830afa06001f030aea840014030acbc80029030ab4c6001f030aa5840015830a8e46001e830a584e0048830a2a0c003e830a1a840015030a0346001f8309ccce00488309b586001f0309a604001503099e42000b8309774a003383096f82000b8309488a003483094082000a83092946002083091984001583090206001f8308fa42000a8308e28600208308d30400158308a3cc003f83088c06001f83086c88002a83085506002083083d46001f8308158a00358307f608002a8307e60400150307b64c004083076ed20060,0,⟨63958981408210,63958981409003,-690,-476662557,-476661763,794⟩⟩
  | 5 => ⟨0,59053,63277,6899,142,0x83241e4300088323fb8c002f8323ea0600178323b5d200468323aa04000f8323a442000883239884000f83238706001883235e4e003603235284001083233b48001f8323180c002f8323068600178322f50600180322e34600178322ae5200478322a284000f03229106001883224a18005e832244420008832238440010032226860018832214c6001703220f0200080321f14a00288321eb4200088321df8400108321cdc600178321a40e003883219804001003219242000883218046001783217444001083216286001883214a88002083213e84001003212c860018032126c20008832102cc00308320f0c600188320e4c400108320ae9200488320848e003883207844001003206646001883205446001983204e02000883203c060018832029c6001883201dc40010032017c20008831ff94a0029831ff3420008831fd50a0028831fcec20008831fbc860019831fb0840010831f98080020831f85c60019031f79840010831f73820008831f550a0029831f3c880020031f2a460019831f1e040010831f17c20008831f05860019831ef9440010831ec212004a831ebbc20008831ea9460019031e844c0031831e71c60019831e40900042831e2dc60018831df612004b031de3860019031dca880021031db8060019831dab840010831d7392004b831d6d420008831d3b500043831d35020008831d15ca002a031cfc880021831cf0040011831ce9c20008031cdd440011831cca460019831c9e4e003b831c3fde007e831c2cc6001a831c20040010831c0d06001a831bf3c80022831bd40a002a831bc0c60019831bba820009831badc40011831b814e003b831b6e06001a031b5b060019831b4e040011031b3b06001a031b34820008831b148a002b831afb080022831ab456005f831aadc20008831a9a86001a831a73cc0033831a6086001a031a4d06001a031a19500045831a12c200098319f28a002b8319cb8c003483199e0e003d831991040011031976c80023831969c4001183194fc8002383193c06001a03192f04001203191b46001a831914c20008831907c400128318f406001a8318d9c800238318c606001a8318b246001b8318a544001183189146001b83188ac20008831869ca002c8318634200098318001e00858317ec06001a8317dec400120317cac6001a8317c4420009,0,⟨59492544673542,59492544674495,-790,-556922295,-556921341,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 63276 30575 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0x134fa009a4e904d15b8268208133e0e0999ce04cbc5026550c13277a0990aa04c664826269c13102809801704bf3c025f6a012f80e09764304ba4c025cf0c12e42a096c2804b3ee0259bf812ca8209646204afff0257c7012b38209553b04a76602533c012926209474e04a23a0250278127d5c093bc3049c68824d368125faa092bc404934f02489c8123e92091d29048b5b82456841224b4090f0b0486698242ed4120c2608ff31047f04823eed011f05c08f49f0479b6823bf4411d85a08e605047123023841011ba7008d9610469718233bbc1185a008c170045c8b822d35c1163f608ac300454a10228d4c113478089727044acc82249e811184c08875404420a021fc9810fafa0875140439af821aae010c74808600c042c608214cbc109ed80849b40421f2820effc106bea0831e00417e8820955c103dce080f6b04056f02022481007de07f33503f36201f90e80fbe2e07d73e03ea4b01f32040f887a07bbc603d69a01ea8e00f4238079ae803cbe181e45900efb2607689803b27c81d76800eb3c80746a003a15201cd9b40e538e0721180389d401c16c40e01d406e80603716a81b4b240d8f5a069dd303487481a291c0cf94006759903338f81921200c5e8c061d930300a3017dd480bc51605c0ed02da7e0158e080a8748000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 63277 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 63277 0 0 [(b0,0),(b1,23815),(b2,37337),(b3,46547),(b4,53477),(b5,59053)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 63277 (word i)
noncomputable def thWf (i : Nat) := high 63277 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 15238374448760312850 s3 30575 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 63276 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 63277 * sg i else 63276+1-63277) (sA i) (sB i) (sp i)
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
end PrimeAP.Th53

noncomputable section
namespace PrimeAP.ThrQ53
open CutSound.PagesQ9 PrimeAP.Th53

def P : Plan := ⟨30575,844818,63276,63277,1⟩
def seed128 : Nat := 340293496534403625748146861385388478643
theorem unit128 : EdgeG.Covers 128 30575 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7921000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999984607821) (vN := 7921008556043) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 912190 9056513285174 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 30575 912190 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 53 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 53 P 329 tlWf thWf :=
  ThrGen.o2_gen 53 P c 329 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ53
end
end

section
/-! Final interval checks for the cyclic group modulo 53. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 53 at mesh 30575. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue53

theorem cover : Edge.Covers 91725 1 (Edge.unit Pilot.Q53.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 53 (Cyclic.tab 53) SegCert.pm (SegCert.ck 53) Pilot.Q53.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 30575 1399991 1000000000 114998 518616 317698 2 2 344996 1900842 :=
  SegCert.window 1000004810 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 53).nc).map
    (fun x => S1DigQ.rowI 53 ((Cyclic.tab 53).res.getD x 0))).Perm Pilot.Q53.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 53 Pilot.Q53.seed 1000000001 114998 27 344996 1900842 518616 20
    Pilot.Q53.us Pilot.Q53.cfg Pilot.S53.s53 (Pilot.WordsP.hsOf Pilot.Q53.rs) (Pilot.Q53.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q53.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 53 91725 1000000001 114998 344996 1900842 518616 20
    Pilot.Q53.cfg Pilot.S53.s53 (Pilot.WordsP.hsOf Pilot.Q53.rs) Pilot.S53.l53 :=
  (SegCert.contexts (lw := 1456) (Pilot.Q53.rs.map Prod.snd) cover Pilot.S53.ok53 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q53.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 53 91725 1000000001 27 Pilot.Q53.cfg Pilot.Q53.us Pilot.S53.s53 :=
  (SegCert.contexts (lw := 1456) (Pilot.Q53.rs.map Prod.snd) cover Pilot.S53.ok53 check rfl).2

end PrimeAP.Glue53
end

namespace PrimeAP.SplitB53
open Pilot.Nd53

theorem hG53 : Pilot.ChainH.cstU 26 29 678101 563104 448107 333111 218113 103117 (fun cu =>
    Pilot.CheckP.bodyGT 26 29 25 81 29 678100 563102 448104 333107 218108 103111 cu
      (Pilot.Q53.wr 1) (Pilot.Q53.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q53.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB53

namespace PrimeAP.SplitRec53
open Pilot.Nd53

theorem plan : SplitRec.Plan Pilot.Check95.p53 pP 26 63282 1508 1404 29 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 1508 26 29 63282 pP.cs
    (SplitRecC2.obGs 26 29 25 563104 81 29 678100 563102 448104 333107 218108 103111 678101 448107 333111 218113 103117 (Pilot.Q53.wr 1) (Pilot.Q53.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 95435912 xGL4.val) (Pilot.CheckP.fldAt 0 95435912 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 1404 26 27 63282 pP.cs
    (SplitRecC2.obRt 1 26 27 678101 563104 448107 333111 218113 103117 true true false (Pilot.Q53.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88854584 xR1L4.val) (Pilot.CheckP.fldAt 0 88854584 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec53 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 53 Pilot.Check95.p53 (Cyclic.tab 53) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p53 (Pilot.Check95.p53.outs Pilot.Q53.o53) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 53).J,
        NdG.RecP Pilot.Check95.p53 Pilot.Q53.o53 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q53.wr 1).A) (B := (Pilot.Q53.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec53

noncomputable section
open CutSound

namespace PrimeAP.Inst53G

def D53 : CutSound.PDesc.PDesc :=
  ⟨30575, 1399991, 114998, 518616, 317698, 2, 2, 344996, 1900842, 26, 29, 9, 27, 9, 27, 81, 25, 1456,
   678101, 563104, 448107, 333111, 218113, 103117, 678100, 563102, 448104, 333107, 218108, 103111, 1404, 1508⟩

abbrev Box53 := WordPair.Box D53 Pilot.Q53.o53

theorem layout53 : WordPair.Layout 53 D53 Pilot.Check95.p53 Pilot.Q53.o53
    false true true false true true Pilot.Fw53.f0.val Pilot.Fw53.f1.val Pilot.Fw53.fT.val where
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

theorem inputs53 : WordPair.Inputs D53 Pilot.Q53.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q53.rs) Pilot.S53.l53 754
    Pilot.Fw53.f0.val Pilot.Fw53.f1.val Pilot.Fw53.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw53.f0.property
  hF1 := Pilot.Fw53.f1.property
  hFT := Pilot.Fw53.fT.property

theorem lowCert53_of (hn : PrimeAP.BridgeP.NodeSoundP 7921000000000 Pilot.Check95.p53 Pilot.Q53.o53 329)
    (B : Box53) : PrimeAP.LowCert 7921000000000 53 :=
  WordPair.lowCert layout53 inputs53 Glue53.WC Glue53.TC Glue53.FC Glue53.T Glue53.perm
    rfl rfl (LongCert.mono LongQ53.longCert (by decide)) hn B

end PrimeAP.Inst53G

end

/-! Packed node certificates for modulus 53, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst53N
open NodeCert Pilot.Nd53 Pilot.Q53 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 53, XsP, R1P, ThrQ53.P, Th53.tlWf, Th53.thWf, pairs 26⟩
def u0 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 0) = true} := ⟨(), by decide +kernel⟩
def u1 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 1) = true} := ⟨(), by decide +kernel⟩
def u2 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 2) = true} := ⟨(), by decide +kernel⟩
def u3 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 3) = true} := ⟨(), by decide +kernel⟩
def u4 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 4) = true} := ⟨(), by decide +kernel⟩
def u5 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 5) = true} := ⟨(), by decide +kernel⟩
def u6 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 6) = true} := ⟨(), by decide +kernel⟩
def u7 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 7) = true} := ⟨(), by decide +kernel⟩
def u8 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 8) = true} := ⟨(), by decide +kernel⟩
def u9 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 9) = true} := ⟨(), by decide +kernel⟩
def u10 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 10) = true} := ⟨(), by decide +kernel⟩
def u11 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 11) = true} := ⟨(), by decide +kernel⟩
def u12 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 12) = true} := ⟨(), by decide +kernel⟩
def u13 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 13) = true} := ⟨(), by decide +kernel⟩
def u14 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 14) = true} := ⟨(), by decide +kernel⟩
def u15 : {_u : Unit // NodePack.verify data 7 (NodePack.atJob data 7 15) = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem ran : NodePack.Run data 7 0 (jobs (NodePack.metaRows data 7)).length := by
  have hr := (NodePack.join (NodePack.join (NodePack.join (NodePack.join (NodePack.one u0.property) (NodePack.one u1.property)) (NodePack.join (NodePack.one u2.property) (NodePack.one u3.property)))
    (NodePack.join (NodePack.join (NodePack.one u4.property) (NodePack.one u5.property)) (NodePack.join (NodePack.one u6.property) (NodePack.one u7.property))))
    (NodePack.join (NodePack.join (NodePack.join (NodePack.one u8.property) (NodePack.one u9.property)) (NodePack.join (NodePack.one u10.property) (NodePack.one u11.property)))
    (NodePack.join (NodePack.join (NodePack.one u12.property) (NodePack.one u13.property)) (NodePack.join (NodePack.one u14.property) (NodePack.one u15.property)))))
  rw [show (jobs (NodePack.metaRows data 7)).length = 16 by decide +kernel]
  exact hr

set_option maxHeartbeats 4000000 in
theorem C53 : NdG.NdCtx 53 p53 (Cyclic.tab 53) pP ThrQ53.P 9 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p53 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 7) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p53.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p53.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o53.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p53.hs)
    [NdRec1G.RB p53 o53 (Cyclic.tab 53) 0, NdRec1G.RB p53 o53 (Cyclic.tab 53) 1] :=
  NdRec1G.box_of (p := p53) (o := o53) (t := Cyclic.tab 53) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o53).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o53).trans (wa 2))

theorem nodeSound53_r {Kc KA : ℕ}
    (C : NdG.NdCtx 53 p53 (Cyclic.tab 53) pP ThrQ53.P Kc KA)
    (hrec : Recs data p53 o53) :
    BridgeP.NodeSoundP 7921000000000 p53 o53 329 :=
  NodePack.sound data 7 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ53.o1 ThrQ53.o2

end PrimeAP.Inst53N
end

namespace PrimeAP
theorem low53 : LowCert 7921000000000 53 :=
  Inst53G.lowCert53_of (Inst53N.nodeSound53_r Inst53N.C53
    (SplitRec53.hrec53 Inst53N.C53)) ⟨SplitB53.hG53, SplitB53.pos2⟩
end PrimeAP
end

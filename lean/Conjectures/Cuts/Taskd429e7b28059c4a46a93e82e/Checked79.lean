import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N79
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 79. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th79
open Pilot Threshold

def c : Thr.Cst := ⟨20386,563285,79232049010180472945920228847,6765468031402058444558083031040,44144787456000,281474976710656000000000,336,1000000000,78⟩
def s3 : Nat := 1461525534671986159680512246547154690230523229769
def jb : Nat := 1267393
def row : Nat → Block
  | 0 => ⟨0,0,15879,997,160,0x81ca95d200a981ca5d08004b81ca15ca005f81ca0782001381c9eb04002681c9c006003a81c9b182001381c93e50009a81c92fc2001381c8d88c007481c88f8a006181c88102001481c86384002781c85502001481c7fc8c007681c7d006003b81c785ca006381c71d4e008b81c6d20a006581c6c302001401c69586003c81c67744002881c649c6003d81c60cc8005181c5ee44002981c5df02001581c5c044002881c59246003e81c55488005281c52606003e81c47a9600e581c46b02001581c3ed1000a881c3dd02001581c34e1200bf81c31dc6004081c2edc6004081c28ccc008181c23bca006c81c22b82001681c20ac4002b81c1fa82001681c1d9c4002c81c1a886004181c1350e009a81c0b01000b281c06d08005981c0080c008781bfb38a007181bf4d4c008881bf3c42001781bf1a04002d81bee646004581be4ad200d081be1686004581bde206004681bdad86004681bd6708005e81bd0e8a007681bcfcc2001881bc91cc008e81bc380a007881bc2602001881bc0204003081bb27d8012381bb1542001981baf084003181bab946004981b9ffd400f881b9a20a007d81b96986004b81b95682001981b91dc6004c81b8f804003381b8e4c2001981b8abc6004c81b88584003381b7fece00b481b7d804003381b78a88006881b76384003481b71548006881b6da46004f81b6b2c4003481b67786005081b6000c009f81b5b008006a81b5370c00a281b4bd4c00a281b47fc6005281b456c4003781b44242001b81b41904003781b40482001c81b39cca008a81b31fcc00a781b2e086005481b2cb82001c81b2a144003881b24c88007181b20cc6005581b1e204003981b1cc82001d81b1a1c4003981b10a8e00ca81b09d8a009181afd792010881af7ec8007681af3bc6005981aef886005a81ad75e2020481ad3086005c81ad1942001f81ac8d8c00ba81ac5ec4003f81ac4742001f81ac1804003f81abd146005f81abb982001f81ab7246005f81ab4284004081ab2a82002081aa5192012181a9d78a00a381a9440c00c581a8f986006381a8e0c2002181a89606006481a84ac6006481a81844004381a7804c00cb81a71a48008881a6cd06006781a67f86006781a5fd8a00ad81a594c8008c81a510ca00b081a4f642002481a3cf16018981a37dc6006d81a32bc6006d81a2bdc8009281a26b06006f81a21786006f81a1dfc4004b81a1c3c2002581a18b84004b81a08c52015481a03606007381a019420026819f888a00c1819f6b820027819ed90a00c4819e80860076819e62c20027819dcdca00c7819dafc20028819d55860078819d19040051819c620c00b8,0,⟨121792876132794,121792876132947,-152,-55753063,-55752909,154⟩⟩
  | 1 => ⟨0,15879,24714,2179,160,0x81e4ed82000c81e4b6cc004981e4a484001801e48906002581e46d86002581e46442000c81e448c6002581e43644001881e41a86002581e3fec6002581e3e306002581e3d9c2000c81e3579c00ae81e31f4c004b81e31602000d81e30344001981e2f9c2000c01e2a4d2007181e29204001a81e26c08003281e25904001981e23308003381e21646002681e1dd0c004d81e1c9c4001981e1ad06002781e1734c004d81e16982000d81e15644001a01e1124e005a01e0e1ca004181e0d802000d01e0a74a004181e089c6002781e08002000d81e04f0a004281dfec54008381dfce86002881dfbac4001a81df7f0c005081df6106002801df3908003581df2504001b81defcc8003581dee8c4001b81dea20e005e81de8dc4001b81de6548003781de324a004381de2842000e81dd98dc00bf81dd8e82000e81dd6f86002981dd5086002a81dd3bc4001b81dcf34e006181dcb48c005381dc804a004681dc5648003881dc36c6002a81dc1706002a81dbe24a004701dbc286002a81dbb7c2000e01db780c005681db5806002a81db4284001d81db2246002b81daf788003981dad706002b81dac184001d81da75ce006581da1ed0007481da13c2000e81d9fe04001e81d9dd46002b81d9d242000f81d9904c005801d97a44001d81d95906002c81d90b8e006881d8f544001d81d8c8c8003c81d890ca004a81d885c2000f81d84d8a004b81d82bc6002d81d82082000f81d80a04001e81d7dcc8003d81d7bac6002d81d7a404001e81d79882000f81d781c4001f81d75f86002d81d73d46002e81d70f48003d81d6f844001f81d6ecc2000f81d6b34a004d81d6624e006c01d6280a004e81d61c42000f81d60504002081d5d648003e81d57810007d81d56c42001081d5254c005f81d4a25600ae81d47e86003081d47282001081d44e46003081d43644002001d42a42001081d40606003181d3c98a005081d35c12009301d3128c006281d2bc4e007281d2a384002181d27e86003281d24cc8004281d2020c006481d1dc86003281d1c384002181d16b4e007681d14586003281d11f86003381d0d30c006681d0acc6003381d09344002281d06cc6003381d06002001181d04644002381d01f86003381cfc50e007981cf9e06003481cf8404002281cf5d06003581cf4fc2001181cf2886003481ce97d600c281ce8a82001181ce3acc006a81ce2044002481cdf806003581cdd006003601cdc282001281cd9a46003681cd7f44002381cd71c2001281cd0590009181cccf08004881ccb3c4002581cca602001281cc3850009281cc0148004a81cbd7c6003781cbbc04002581cb149800e0,0,⟨91981764670060,91981764670373,-310,-126614844,-126614530,314⟩⟩
  | 2 => ⟨0,24714,30768,3361,160,0x81f6a504001281f69e42000a81f690c4001281f67c46001b81f64cce003f81f62aca002e81f62402000981f5e652005281f5d1c6001b01f5c404001281f5bd42000a81f5af84001281f59ac6001b01f5718c003881f55cc6001b81f555c2000981f52c4c003801f5098a002e81f50282000981f4edc6001c81f4af12005481f48c0a002f81f476c6001c81f45ac8002501f445c6001c81f43784001381f43082000a01f41b46001c81f40d44001301f3c654005e81f3a2ca002f81f38648002681f37106001d81f34d4a003081f34602000981f3224a003081f31b02000981f30586001d81f2e18a003081f2da42000a81f2b64a003081f2af02000a81f28aca003081f28382000a81f26dc6001d81f2494a003001f21dcc003a01f207c6001e81f1f1c6001d01f1dbc6001d81f1afcc003b81f1a882000a81f199c4001381f1660e004581f14fc6001e81f14104001381f139c2000a81f0fe50005081f0d18c003b81f0bb46001e81f0b3c2000a01f0a4c4001481f086c8002881f07046001e81f03410005081f01d86001e81f01602000a81efc296006f81efabc6001f81efa442000a81ef8d46001e81ef7686001f81ef6744001481ef5f82000a81ef31cc003e81eedd16007001eea70e004881ee8fc6001f81ee8044001581ee51cc003e81ee4a02000b81ee3286001f81ee2304001581ee1b42000a81ee03c6001f81edf404001501eddc86001f81edad8c003f81ed8e08002a81ed7e44001501ed5ec8002a81ed4706002081ed1f4a003581ed1742000a81ed0784001681eccfce004a01ecb7c6002081eca7c4001581ec9fc2000b81ec5792006081ec3f86002081ec2f44001681ebf6ce004b81ebce4a003681ebc642000b01ebb604001681ebadc2000a81eb5416007881eb3b86002181eb2306002181eb0208002b81ead90a003781eab808002c81eaa744001681ea8e86002181ea548e004e81ea43c4001681ea3b82000b81ea098c004381e9c690005981e9ad46002281e99406002281e97248002d81e958c6002181e94804001781e92e86002201e90c88002d81e8f306002281e8c88a003981e8c002000b81e8954a003901e88c82000c81e861ca003981e85902000b01e83f46002381e82e04001781e81446002281e80b82000c81e7f186002281e7e044001781e7d782000c81e7ac4a003a81e79206002381e75dcc004681e73ac8002e81e6da16008181e6d142000c81e6bfc4001781e6b6c2000c81e6a504001881e681c8002f81e63a90005f01e631c2000c81e5e152006b81e5c646002481e57e90006081e57542000c81e52d10006081e52402000c81e4f68a003d,0,⟨78045892359811,78045892360284,-444,-191448635,-191448161,474⟩⟩
  | 3 => ⟨0,30768,35486,4523,160,0x82047008001c82046544000f820455460015020434cc002b82042f8200088204148a002482040f02000782040444000e8203fec200078203f404000f8203e3c600158203de4200080203ce0600158203b30a002582035be000748203404a002482032a48001e82031f44000e82030f0600160203098200088202fe84000e8202b6da00608202ab84000f82029b0600168202958200078202744c002d82026904000e82026382000882023192004382022644000e820220c200088202100600160201f40a00260201ee4200078201d24a00258201c18600178201bbc200078201b084000f82019fc6001702019a02000782017e0a002682017842000782016d04001082015c06001682014548001e8201344600178201234600178201124600160200c29c006b8200bcc200078200b18400108200894e003582006c8a002602004a0c002e820044420008820033060017820021c6001781fff390003e81ffedc2000881ffdc46001781ffb98c002e01ff9c8a002781ff738e003681ff6804001081ff6202000881ff5644000f81ff2192004781fefe4c002f81fee6c8001f01fed506001881fec944000f81feb1c8002081fea5c4001081fe7c4e003781fe6a86001801fe58c6001801fe2312004781fe1744001081fe0546001881fdf346001881fde146001881fddb42000881fdb74c003081fda546001881fd9944001001fd6f0e003881fd62c4001081fd4ac8002181fd264c003001fd080a002981fcf5c6001881fcef82000881fcd10a002981fccb02000881fcb8c6001881fcac84001181fc9a06001881fc87c6001981fc5cce003981fc5084001081fc4a42000881fc2b8a002a81fc1906001881fc0048002181fbedc6001981fbe144001181fbdb02000881fbb5cc003181fb96ca002a81fb8406001901fb7146001901fb5e86001981fb5842000881fb32cc003281fb1fc6001981fb008a002a01fafa42000901fac192004b81faa1ca002a81fa758e003c81fa68c4001181fa428c003281fa3c42000981fa2906001981fa1c44001181fa1602000981fa0904001181f9bc58006701f9b5c2000881f9a286001a01f99584001181f9688e003c81f95b84001181f94806001a81f94182000901f934c4001181f9074e003d81f8e04c003401f8d304001181f8b908002381f8a546001a81f8848a002c81f87106001a81f85d46001b81f856c2000881f84306001b81f835c4001181f82f42000981f7fa50004681f7be92005001f7b802000981f7aac4001281f796c6001a81f77c08002481f74690004781f73286001b01f72bc2000981f70a4a002d81f70382000981f6b298006b,0,⟨69225798688185,69225798688818,-566,-253158678,-253158044,634⟩⟩
  | 4 => ⟨0,35486,39202,5701,160,0x820f56c80017820f4dc4000c820f49820006820f4084000c820f1394003c820efd0a001e820ef8820006820ee20a001e820edd820006020ec28c0024820eb944000c820eb4c20006020e9e4a001f820e7e8e002a820e7584000c020e70c20006820e558c0024820e3eca001f820e31060012820e2c820006820e15ca001f820e11420006820dfa4a001e820dec860012020ddec60013820dd1060012820dcc820006820dbec60013020db584000c820d99cc0025820d70520037820d548c0025820d42080019820d18520037820d0f04000d820d01060012820cfc420007820cee860012820cd70a001f820cd2820007820cc904000c020ca84e002c820c9f04000c020c9a420006820c8c460013020c58960045020c53c20006020c4a84000d820c45c20006820c2e4a0020820c1b480019820c11c4000c820be7520039820be2820007020bcaca001f020bb7c8001a820bae44000c820ba0060013020b7e8e002d820b66ca0020820b53880019820b3b8a0020820b2d460013820b1ec60013820b10860014820b0b820006820afd460013820ae50a0020820ad6860014820ac3480019820ab4c60014020aab04000d820aa6420006020a9c84000d820a97c20006820a7f8a0021820a7ac20006820a5d8c0027020a53c4000d820a45460014820a36860013820a31c20007820a23060013820a144600148209fc0a00208209cfd2003b8209bc48001a8209b244000d8209a386001482098fc8001a82098604000e820981020006820945d8004f82092d0a002102092802000702091e04000d82090f4600148208fb48001b8208e24a00218208dd4200068208c48a00228208b088001a8208924c00288208794a002282087442000782085b0a002102085602000782084c04000d82083d060014020828c8001b82081986001482080a86001582080044000d8207f10600148207dcc8001b8207af12003d8207a504000e02077712003d82077202000782076286001402075884000e02074408001b02073486001502072a44000d82071ac600158206f6ce00308206d80c00298206cd84000e0206be06001582069a0e003082068a46001502068004000e02067ac20006820660ca002382065b8200078206418a002382063c82000782062cc6001582062244000d82061286001582060d8200078205fdc600158205f344000e8205d3cc002a8205c40600158205af08001c82059f46001582058f8600158205750a002382056008001d82055544000e020550020007820505dc00638204f5c600158204f08200078204e5c4000e0204c08e00328204b08600168204a04600158204858a0024,0,⟨63048682697162,63048682697955,-678,-311654777,-311653983,794⟩⟩
  | 5 => ⟨0,39202,42068,6841,145,0x8217cd0100018217c14600108217a60e002402179e44000a82178ec800158217774c001f82176b86001082175fc6001002175406000f821730d2002f82172904000b02171d4600108216ee18003f8216ea0200058216e204000a0216d64600108216ca8600100216c68200050216b2ca001b8216aec200058216a6c4000a82169b06001082167f4e002582167744000b02167342000582166746001082165f84000b82165386001082164388001582163b84000a02162b880016821613cc0020821607c600108215ffc4000a8215db9200308215bf8e00268215b784000b0215ab46001082159f46001082159b42000582158f46001082158306001082157b04000b021577020006821562ca001b82155ec2000582154a8a001b82154642000582153a46001182153204000a821521c80016821515c6001002150d84000b8215098200068214f50a001b8214e4c800150214d88600118214d084000b8214cc4200058214c00600108214b804000b82149312003182148f020006821482c6001002146a0c002182145dc6001182143cd0002c82143046001082140b5200320213fec600100213ee4800160213e1c600118213d984000b0213d54200058213b410002d8213b002000582138e90002d82138a8200058213758a001c021364c8001682135c84000c82135842000502135004000b8213434600118213260e00270212f7d6003e8212e6c800168212da4600118212d1c4000c8212c50600108212b448001782129f0a001c82129246001182128e02000682128584000b821267ce002882125b06001102124e460011821245c4000b021239060011021234c2000682121f8a001c82120e4800178211df56003f8211db0200068211ce0600118211b44c00228211a746001102119a86001202117810002e82117382000582115e0a001d8211440c0023821125ce002882111d04000c821102cc00238210f18800178210e44600110210dbc4000c0210ce8600118210ca4200068210c184000c8210b44600118210a2c80018821095c6001182108886001282107fc4000c82107286001182106e4200068210584a001d821053c2000602104b04000c8210119a004c821004460012820ffb84000c020fee460012820fe9c20005020fdc860012020fcf460012820fc644000c820fab8c0023820fa7420006820f99c60012820f8c860012820f68d00030,0,⟨58546575670451,58546575671404,-778,-365119924,-365118970,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 42067 20386 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0xce02e066e27033658819ace00cd4780666c003329f0198ee40cc5680660a8032f090196fec0cb5dc06559b032a430194fec0ca5ca064f0d0326f881935880c98880648500322b9819137c0c876c06432203201a018fe740c7816063907031a5e818ce000c6200062fbe0316eb818ad200c53fc06280c03130a8188dc00c4030061d62030cf98185cac0c2a1e0613a50307ac0183a7c0c18e0060a3b03046001820040c088005ffaa02ff72017f5580bf5f805f89d02fbe8817d5a40be5f605eee002f630817ae2c0bd20405e67302f10f8177df00baece05d67d02e87601738580b985c05c85202e32e81709a00b78b205ba4b02dca1016dcb40b65ea05afbe02d6c9816a9280b525e05a39302d13801672a80b2fe405958d02c85801633e40b14ee0586a702c164015f6100af2fa0576c402bab2815b9a00ad43a055fca02ae610156ce80ab044054cfb02a2580150bf80a7f22053a56029c48814ccb40a5b54052805028f2781471440a2c7c05121b0288018142f0c09fd1804f08f027713013a4fc09cd8404d9e9026ba10133c74098d5c04c0e3025bf6812ba780956de049ad6024bb001232b4090a8804695d023060811715008a674044e8b022272010c150083f4e0400fb01fd2c00fb1f807ac2803ce1e01da3f80e5f2c070516000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 42068 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 42068 0 0 [(b0,0),(b1,15879),(b2,24714),(b3,30768),(b4,35486),(b5,39202)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 42068 (word i)
noncomputable def thWf (i : Nat) := high 42068 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 22713803423623862550 s3 20386 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 42067 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 42068 * sg i else 42067+1-42068) (sA i) (sB i) (sp i)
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
end PrimeAP.Th79

noncomputable section
namespace PrimeAP.ThrQ79
open CutSound.PagesQ9 PrimeAP.Th79

def P : Plan := ⟨20386,563285,42067,42068,1⟩
def seed128 : Nat := 340299059293794302360540159526053075776
theorem unit128 : EdgeG.Covers 128 20386 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7873000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999951121115) (vN := 7873282825026) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 609448 9625321752828 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 20386 609448 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 79 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 79 P 336 tlWf thWf :=
  ThrGen.o2_gen 79 P c 336 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ79
end
end

section
/-! Final interval checks for the cyclic group modulo 79. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 79 at mesh 20386. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue79

theorem cover : Edge.Covers 61158 1 (Edge.unit Pilot.Q79.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 79 (Cyclic.tab 79) SegCert.pm (SegCert.ck 79) Pilot.Q79.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 20386 1400024 1000000000 76675 345790 211827 2 1 230027 1267394 :=
  SegCert.window 1000008306 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 79).nc).map
    (fun x => S1DigQ.rowI 79 ((Cyclic.tab 79).res.getD x 0))).Perm Pilot.Q79.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 79 Pilot.Q79.seed 1000000001 76675 27 230027 1267394 345790 20
    Pilot.Q79.us Pilot.Q79.cfg Pilot.S79.s79 (Pilot.WordsP.hsOf Pilot.Q79.rs) (Pilot.Q79.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q79.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 79 61158 1000000001 76675 230027 1267394 345790 20
    Pilot.Q79.cfg Pilot.S79.s79 (Pilot.WordsP.hsOf Pilot.Q79.rs) Pilot.S79.l79 :=
  (SegCert.contexts (lw := 2184) (Pilot.Q79.rs.map Prod.snd) cover Pilot.S79.ok79 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q79.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 79 61158 1000000001 27 Pilot.Q79.cfg Pilot.Q79.us Pilot.S79.s79 :=
  (SegCert.contexts (lw := 2184) (Pilot.Q79.rs.map Prod.snd) cover Pilot.S79.ok79 check rfl).2

end PrimeAP.Glue79
end

namespace PrimeAP.SplitB79
open Pilot.Nd79

theorem hG79 : Pilot.ChainH.cstU 39 29 452005 375331 298657 221984 145309 68636 (fun cu =>
    Pilot.CheckP.bodyGT 39 29 25 81 29 452004 375329 298654 221980 145304 68630 cu
      (Pilot.Q79.wr 1) (Pilot.Q79.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q79.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB79

namespace PrimeAP.SplitRec79
open Pilot.Nd79

theorem plan : SplitRec.Plan Pilot.Check95.p79 pP 39 42073 2262 2106 29 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 2262 39 29 42073 pP.cs
    (SplitRecC2.obGs 39 29 25 375331 81 29 452004 375329 298654 221980 145304 68630 452005 298657 221984 145309 68636 (Pilot.Q79.wr 1) (Pilot.Q79.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 95179110 xGL4.val) (Pilot.CheckP.fldAt 0 95179110 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 2106 39 27 42073 pP.cs
    (SplitRecC2.obRt 1 39 27 452005 375331 298657 221984 145309 68636 false true false (Pilot.Q79.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88615722 xR1L4.val) (Pilot.CheckP.fldAt 0 88615722 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec79 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 79 Pilot.Check95.p79 (Cyclic.tab 79) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p79 (Pilot.Check95.p79.outs Pilot.Q79.o79) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 79).J,
        NdG.RecP Pilot.Check95.p79 Pilot.Q79.o79 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q79.wr 1).A) (B := (Pilot.Q79.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec79

noncomputable section
open CutSound

namespace PrimeAP.Inst79G

def D79 : CutSound.PDesc.PDesc :=
  ⟨20386, 1400024, 76675, 345790, 211827, 2, 1, 230027, 1267394, 39, 29, 9, 27, 9, 27, 81, 25, 2184,
   452005, 375331, 298657, 221984, 145309, 68636, 452004, 375329, 298654, 221980, 145304, 68630, 2106, 2262⟩

abbrev Box79 := WordPair.Box D79 Pilot.Q79.o79

theorem layout79 : WordPair.Layout 79 D79 Pilot.Check95.p79 Pilot.Q79.o79
    true true false false true false Pilot.Fw79.f0.val Pilot.Fw79.f1.val Pilot.Fw79.fT.val where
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

theorem inputs79 : WordPair.Inputs D79 Pilot.Q79.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q79.rs) Pilot.S79.l79 1131
    Pilot.Fw79.f0.val Pilot.Fw79.f1.val Pilot.Fw79.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw79.f0.property
  hF1 := Pilot.Fw79.f1.property
  hFT := Pilot.Fw79.fT.property

theorem lowCert79_of (hn : PrimeAP.BridgeP.NodeSoundP 7873000000000 Pilot.Check95.p79 Pilot.Q79.o79 336)
    (B : Box79) : PrimeAP.LowCert 7873000000000 79 :=
  WordPair.lowCert layout79 inputs79 Glue79.WC Glue79.TC Glue79.FC Glue79.T Glue79.perm
    rfl rfl (LongCert.mono LongQ79.longCert (by decide)) hn B

end PrimeAP.Inst79G

end

/-! Packed node certificates for modulus 79, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst79N
open NodeCert Pilot.Nd79 Pilot.Q79 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 79, XsP, R1P, ThrQ79.P, Th79.tlWf, Th79.thWf, pairs 39⟩
def u0 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 0) = true} := ⟨(), by decide +kernel⟩
def u1 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 1) = true} := ⟨(), by decide +kernel⟩
def u2 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 2) = true} := ⟨(), by decide +kernel⟩
def u3 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 3) = true} := ⟨(), by decide +kernel⟩
def u4 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 4) = true} := ⟨(), by decide +kernel⟩
def u5 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 5) = true} := ⟨(), by decide +kernel⟩
def u6 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 6) = true} := ⟨(), by decide +kernel⟩
def u7 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 7) = true} := ⟨(), by decide +kernel⟩
def u8 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 8) = true} := ⟨(), by decide +kernel⟩
def u9 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 9) = true} := ⟨(), by decide +kernel⟩
def u10 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 10) = true} := ⟨(), by decide +kernel⟩
def u11 : {_u : Unit // NodePack.verify data 10 (NodePack.atJob data 10 11) = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem ran : NodePack.Run data 10 0 (jobs (NodePack.metaRows data 10)).length := by
  have hr := (NodePack.join (NodePack.join (NodePack.join (NodePack.one u0.property) (NodePack.join (NodePack.one u1.property) (NodePack.one u2.property)))
    (NodePack.join (NodePack.one u3.property) (NodePack.join (NodePack.one u4.property) (NodePack.one u5.property))))
    (NodePack.join (NodePack.join (NodePack.one u6.property) (NodePack.join (NodePack.one u7.property) (NodePack.one u8.property)))
    (NodePack.join (NodePack.one u9.property) (NodePack.join (NodePack.one u10.property) (NodePack.one u11.property)))))
  rw [show (jobs (NodePack.metaRows data 10)).length = 12 by decide +kernel]
  exact hr

set_option maxHeartbeats 4000000 in
theorem C79 : NdG.NdCtx 79 p79 (Cyclic.tab 79) pP ThrQ79.P 13 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p79 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 10) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p79.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p79.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o79.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p79.hs)
    [NdRec1G.RB p79 o79 (Cyclic.tab 79) 0, NdRec1G.RB p79 o79 (Cyclic.tab 79) 1] :=
  NdRec1G.box_of (p := p79) (o := o79) (t := Cyclic.tab 79) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o79).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o79).trans (wa 2))

theorem nodeSound79_r {Kc KA : ℕ}
    (C : NdG.NdCtx 79 p79 (Cyclic.tab 79) pP ThrQ79.P Kc KA)
    (hrec : Recs data p79 o79) :
    BridgeP.NodeSoundP 7873000000000 p79 o79 336 :=
  NodePack.sound data 10 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ79.o1 ThrQ79.o2

end PrimeAP.Inst79N
end

namespace PrimeAP
theorem low79 : LowCert 7873000000000 79 :=
  Inst79G.lowCert79_of (Inst79N.nodeSound79_r Inst79N.C79
    (SplitRec79.hrec79 Inst79N.C79)) ⟨SplitB79.hG79, SplitB79.pos2⟩
end PrimeAP
end

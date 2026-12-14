import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N73
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 73. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th73
open Pilot Threshold

def c : Thr.Cst := ⟨22085,610231,79231750015113382290964315649,6251635016358864132313165332480,44144787456000,281474976710656000000000,323,1000000000,72⟩
def s3 : Nat := 1461523696234634787857269771205342956289521788787
def jb : Nat := 1373019
def row : Nat → Block
  | 0 => ⟨0,0,17202,997,160,0x81f0cdd200b781f09048005281f0434a006781f033c2001581f014c4002981efe646003e81efd6c2001581ef59d000a681ef4a02001581eeeb8c007e81ee9c8a006a81ee8c82001581ee6cc4002a81ee5d02001581edfd4c008081edcd06004081ed7c8a006c81ed0b4e009781ecb9ca006c81eca982001601ec7846004281ec5784002b81ec2646004281ebe448005881ebc304002c81ebb282001681eb9144002d81eb5f46004281eb1c88005981eaea46004381ea309600f881ea1f82001781e9971000b681e985c2001781e8ead200ce81e8b6c6004681e88286004581e8198c008c81e7c18a007681e7b002001781e78cc4002f81e77b02001881e75784002f81e72246004781e6a50e00a781e6151000c081e5cc88006181e55f0c009281e5034a007a81e4948c009481e48202001881e45d04003281e42546004a81e37c9200e181e34406004b81e30b06004c81e2d246004c81e285c8006681e2260a008081e212c2001981e19ecc009b81e13dca008181e12a42001a81e10304003581e01698013b81e002c2001a81dfdb04003581df9f06005081ded614010c81de708a008881de3346005181de1ec2001c81dde146005281ddb844003681dda382001c81dd6586005381dd3c44003781dcaa4e00c281dc8084003881dc2c48007081dc0204003981dbad48007181db6d86005581db42c4003981db0286005681da810c00ac81da2a48007481d9a74c00ae81d9234c00b081d8e0c6005981d8b444003b81d89e02001e81d87184003b81d85b02001e81d7eaca009681d7634c00b581d71f06005b81d70802001e81d6da84003d81d67e88007b81d63946005c81d60b04003e81d5f3c2001f81d5c544003e81d5218e00da81d4ab8a009d81d3d512011e81d37508008081d32c46006181d2e386006181d140a2022f81d0f546006481d0dc42002281d0450c00c981d01204004481cff8c2002281cfc5c4004481cf78c6006781cf5f42002281cf1206006781cede44004581cec442002281cdd952013a81cd550a00b081ccb54c00d581cc6486006c81cc49c2002381cbf886006d81cba746006c81cb7084004981cacc0c00db81ca5d48009481ca09c6006f81c9b5c6007081c9290a00bc81c8b788009881c8284a00be81c80b82002781c6cc1601aa81c673c6007581c61b06007781c5a3c8009f81c54a06007781c4efc6007981c4b344005081c494c2002981c45804005181c34392017181c2e646007c81c2c702002a81c22a0a00d181c20a82002a81c16c0a00d381c10c06008081c0ec02002b81c04a8a00d781c02a02002c81bfc846008281bf8684005881bec08c00c6,0,⟨122085723342828,122085723342981,-152,-60404842,-60404688,154⟩⟩
  | 1 => ⟨0,17202,26839,2179,160,0x820d618a0042820d5782000d820d1c4c004f820d0884001b020ceac60027820ccd060028820cc302000d820ca5060028820c9144001b820c73460028820c55460028820c37060028820c2d02000d820b9fdc00bd820b630c0051820b58c2000d820b4484001b820b3a42000e020ade52007b820ac9c4001b820aa0c80037820a8c04001b820a62c80037820a43c6002a820a05cc00528209f104001c8209d1c6002a8209930c0053820988c2000e820973c4001c02092a4e00628208eb0c00540208b60a004782089646002a82088bc2000e8208568a00478207eb94008f8207cb86002b8207b604001d8207754c0056820754c6002b02072988003a820713c4001d8206e848003a8206d284001d820685ce006682067004001d82064408003b82060cca0049820601c2000f8205669c00cf82055b42000f820539c6002d82051846002c820501c4001e8204b30e006982046f4c005b8204368a004b82040948003d8203e706002d8203c4c6002e82038b8a004c02036906002e82035d8200100203184c005c8202f586002e8202de44001f8202bb86002f82028d08003e82026a06002e820252c4001f8202008e006e8201a250007e82019682000f82017ec4002082015b46002f82014f4200108201080c005f0200f00400208200cc4600308200784e007082006004002082002fc8004181fff34a005081ffe742001081ffaa4a005281ff85c6003081ff7982001181ff6104002081ff3008004281ff0b46003181fef284002181fee642001081fecd84002181fea886003181fe8346003281fe51c8004281fe38c4002181fe2c42001181fdedca005381fd960e007501fd570a005481fd4a42001181fd3104002281fcfe48004481fc9890008781fc8b82001281fc3ecc006681fbb0d600bd81fb8a06003481fb7d02001181fb5606003481fb3bc4002301fb2ec2001281fb0786003481fac60a005781fa4f52009f01f9ffcc006a81f9a24e007c81f98784002481f95f46003681f92988004781f8d88c006c81f8afc6003781f894c4002481f8354e007f81f80c46003781f7e306003781f7904c006e81f766c6003781f74b44002581f72186003881f71382001281f6f7c4002581f6ce06003881f66bce008381f64186003881f62544002681f5fb06003881f5ecc2001381f5c246003981f5255600d181f51702001381f4c0cc007381f4a3c4002781f47886003a81f44d06003a01f43e82001381f412c6003a81f3f584002781f3e702001481f37190009c81f336c8004f81f31904002781f30a42001481f29390009f81f25788004f81f22ac6003c81f20c84002881f1575800f2,0,⟨92274611880094,92274611880407,-310,-137172346,-137172032,314⟩⟩
  | 2 => ⟨0,26839,33457,3371,160,0x8220ef820009822097d80075822089440014822081c2000a82207344001382205d06001e8220298e0044822004ca0031821ffd42000a821fba920059821fa446001e821f8e06001e821f7f440014821f68c6001d021f3c0c003c821f2586001e821f1e02000a821ef10c003c021ecb4a0032821ec3c2000a821ead46001e821e6952005b821e434a0033821e2c86001e821e0e080029021df746001e821de8040014821de042000b021dc946001e821dba040015821d46de0099821d28080029821d10c6001f821cea0a0034821ce242000a821cbb8a0034821cb3c2000a821c9c460020821c754a0034821c6d82000a821c468a0034821c3e82000b821c174a0034821c0f82000a821bf8060020821bd08a0034021ba14c003f021b9942000b021b89840015821b71c60020021b59c60020821b2a0c003f821b2242000b821b12440015821ada4e004b821ac2460020821ab2440015821aaa42000b821a69d00056821a398c0040821a21460020821a1902000b021a08c400168219e888002b8219d006002182198ed0005782197646002082196e02000b821913d600798218fb4600208218f302000b8218da4600218218c18600218218b0c400178218a882000b821876cc004282181b56007a0217e0ce004e8217c78600228217b6c400168217844c004382177bc2000c82176286002182175184001782174942000b82172fc6002282171ec400170217054600228216d24c00448216b048002d82169f0400178216634e00508216384a003982162fc2000b82161e8400178215e20e00510215c80600238215b6c400178215ae02000b821560120068821545c600238215344400188214f70e00518214cb4a003b8214c242000c0214b0c400178214a802000c821446d6008182142c4600248214118600238213ee0800300213d34600238213c144001882139d88003082138bc40018821370c60024821331ce005482131fc40018821316c2000c8212e08c004882129810006182127cc6002482126146002582123cc8003082122146002582120f0400188211f38600250211cec800318211b3060025821184ca003e82117b82000c82114d4a003e02114402000c8211158a003e82110c42000c0210f04600268210dd8400198210c18600258210b842000c82109c06002682108944001982108002000c8210510a003f821034c60026820ffc0c004b820fd6080033820f6d56008c820f63c2000c820f5084001a820f4702000d820f34040019820f0d880033820ec0900067820e5fd40081820e42860027020e120a0041820df4860027820deac2000d820d9c900068820d92c2000d,0,⟨78165321910428,78165321910901,-446,-208480927,-208480453,474⟩⟩
  | 3 => ⟨0,33457,38443,4549,160,0x822f7a88001f822f6ec40010822f5d860017022f3a4c002f822f34820008822f174a0027822f11820007822f05c40010822effc20008822ef4040010822ee2860017822edcc20008022ecb060017822ead8a0028022e844e0037822e4f120047822e318a0027822e19c80020822e0dc40010822dfc060018022df6020007822dea040010822d9c5a0068822d90440010822d7e460018822d78420008822d544c0030822d48440010822d42420008822d0c120048822cffc40011822cf9c20008822ce7c60018022cc94a0028022cc3420008822ca50a0029822c92c60018822c8c820008822c80840010822c6e060019022c68020008822c498a0029822c43420008822c37040010822c24c60019822c0c480020822bf9c60019822be7460019822bd5060018022b7e9c0073822b78420009822b6c040010822b408e003a822b218a0029022afc0c0032822af5c20009822ae3060019822ad0460019022ac3c40010822a9e4c0032822a98020009822a85060019822a5f4c0032022a3fca002a822a138e003b822a07040011822a00c200098229f40400108229bad2004d8229948c003382297b08002282295b4a002a822941880022822934c40011822907ce003c8228f486001a0228e146001a0228a712004d82289a440011822886c6001a82287346001a82285fc6001a8228594200098228324c003482281ec6001a822811c400110227e40e003d8227d6c400128227bcc800238227954c00340227744a002c82276086001b82275a0200088227390a002c82273242000982271e86001b8227114400118226fd46001b8226e986001a8226bace003f8226ad8400118226a6c200098226858a002d82267186001a82265688002482264286001b82263504001282262e4200098226060c00368225e44a002d8225d006001b0225bbc6001b8225a0c800248225780c003682256386001b8225418a002e02253ac200090224fd5200528224db0a002d0224b1cc00378224ab02000982249d440013822473cc003782246d02000982245846001c82244a4400128224438200098224358400138223e258006f0223db4200098223c686001c0223b88400138223878e004182237984001382236486001c82235d82000902234f84001382231e4e00418222f40c00390222e5c400138222c98800258222b446001d822290ca002f022289c2000a82227b84001282226606001d82225f02000982224986001d82223b44001382223402000a8221fad0004c8221ba5200560221b302000a8221a484001382218f06001d82217208002682213850004d82212286001d02211b42000a8220f6ca0031,0,⟨69247380820361,69247380820994,-570,-276473545,-276472911,634⟩⟩
  | 4 => ⟨0,38443,42520,5701,160,0x823b5d500033823b49c8001a823b4004000d823b3b420007823b3184000d823b01140040823ae88a0021823ae3c20006823acb4a0021823ac6820006023aa90c0028823a9f44000d823a9a420006023a81ca0021823a5f8e002e823a5584000d023a50c20006823a334c0028823a1a8a0021823a0bc60013823a06c200078239ee0a00218239e90200078239d04a00218239c14600140239b28600138239a386001482399e82000782398fc60014023985c4000d823967cc002882393ad2003c82391ccc0028823908c8001b8238db92003c8238d144000e8238c24600148238bd4200068238ae06001502389f060014823894c4000d82388fc2000782388584000e0238624e002f82385804000d023853020007823843c6001402380bd6004b0237fc8600148237f74200078237ddca00228237c948001c8237bf04000d82379112003e82378bc200070237720a002202375d88001b82375344000e823743c6001502371f8e0030823705ca00228236f108001c8236d70a00238236c78600148236b7c600158236a84600158236a30200078236934600158236794a0023823669860015823654c8001b82364506001502363a84000e82363542000702362ac4000e82362582000782360b4a00238236060200078235e68c002a0235dbc4000f8235cc0600158235bc4600158235b70200078235a706001582359746001582357cca002382354d12004082353788001d82352d04000e82351d06001582350788001d8234fd04000e8234f78200078234b758005682349c8a002302349702000802348c44000e82347c46001582346688001d82344b8a002482344642000782342b4a002482341588001d8233f50c002c8233d9ca00248233d44200078233b94a00250233b3c200078233a8c4000e8233988600168233724e0033823361c60016823356c4000f82334646001682333048001d8232fed200428232f3c4000f0232c21200428232bc8200078232ac0600160232a0c4000f02328ac8001e02327a06001602326f04000f82325e4600168232374e0034823215cc002d82320a84000f0231f9c600168231d28e00348231c1c600170231b684000f0231b0c20007823194ca002682318f020007823172ca002682316d42000782315c46001782315104000f82314006001782313a42000782312946001782311e04000f8230fbcc002e8230eac600168230d408001f8230c30600168230b1c600178230954a002682307e48001f823072c4000f02306d02000882301cdc006b82300b460017823005820008822ffa04000f022fd18e0036822fc0460017822faec60018822f91ca0026,0,⟨63304703547761,63304703548554,-678,-337597124,-337596330,794⟩⟩
  | 5 => ⟨0,42520,45606,6857,145,0x82448983000682448104000c82447d02000582447484000b824467c6001182444a4e002802444204000b824431080016824417cc002282440b0600118243fe4600118243cb5800448243c2c4000b0243b606001182438318004482437ec2000682437604000c02436946001182435c860011024358420005024342ca001d82433e820006824335c4000b82432906001182430b0e002882430244000c0242fe0200068242f10600118242e884000b8242db8600128242ca4800178242c1c4000b0242b4c600110242b04200068242968c0023824289860011824280c4000c824259d2003482423b4e002882423284000c024225860011824218460012824214020006824206c600118241f9c600128241f104000b0241ec8200068241d6ca001d8241d24200068241bc8a001d8241b80200068241aac600128241a204000c8241908800178241834600128241760600118241600a001e82414e48001702414106001282413844000c824133c2000682412686001182411dc4000c8240f5d200358240f14200068240e40600120240c94c00248240bc06001182409850003082408ac6001282406292003602405506001202404348001782402cca001e024028420006824004500030823fffc20006823fdb900031823fd7020006823fc08a001e023fae480018823fa544000c823fa0c20006023f97c4000c823f8a060012823f6a4e002b023f38560042823f25c80019823f18460012823f0f04000c823f01460013823eef080018823ed80a001f823eca460012823ec5c20006823ebc84000c823e9c4e002b823e8e860013023e80860012823e7784000c023e69860013023e65020006823e4dca001f823e3b480019823e08560044823e03820006823df5c60012823dd9cc0026823dcbc60012023dbdc60013823d93d20038823d7c4a001f823d600c0026823d3f4e002c823d35c4000c023d23080019823d1984000d823d06c80019823cf8860013023cef04000d023ce0c60013823cdc420006823cd2c4000c823cc4860013823cb188001a823ca3460013823c95060013823c8b84000c823c7d460013823c78820007823c60ca001f823c5c020007023c5244000d823c145a0052823c05c60014823bfc44000c023bedc60014823be9020006023bdac60013023bcc460013823bc284000d823ba5cc0027823ba0c20006823b92860013823b84060014,0,⟨58714599106233,58714599107186,-780,-396679638,-396678684,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 45605 22085 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0xdf2e406f759037ae181bd0ac0de63406ef530376d881bb0300dd5e206e8b90372f601b8ea40dc50a06dcc0036dca81b6bf80db3a206d5a7036a3981b4f640da54606ce5a0365a001b2a800d92bc06c8bd0362c881b13b80d822006bdcb035c9301adf380d6a3206b3bc0358d681abb9c0d5b0406ab650354a281a99a00d4590069fd8034e1001a64700d2da806954b03485181a3f680d1af8068b190344bf01a22c00d093c067fa6033f67819f4800cf52a067802033b93019d22c0ce3d2066d76033561019a7640cce36066455032fd281973280ca81006530a03268101927c40c8fc00643b10320c9818f5280c6d7206347f0319b0018c4780c591806291103135c0188ca00c43ea061be2030d5381851980c1e92060cb10303b60180d9c0c015e05fc8e02fc2d817ca9c0bdc9405eb5702f4ed81789240bbb4605d27402e79501736040b945005be1302da8b816cd040b5f1605a9e002d3fa816887c0b384c05960802c5c1816256c0b058c057e4b02be03015ddb00ad2360559f302abab015481c0a9eaa05416a029f45014d6dc0a592805264e028e4c8144a0c0a1e2004fd15027caa813b6f809cb6e04c77d025f14812e578095f0204aa6e024ffc81226c808ef44046ad902279b81100d4084fda041f4d0201c580f91cc079adc000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 45606 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 45606 0 0 [(b0,0),(b1,17202),(b2,26839),(b3,33457),(b4,38443),(b5,42520)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 45606 (word i)
noncomputable def thWf (i : Nat) := high 45606 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 20988704429424581850 s3 22085 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 45605 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 45606 * sg i else 45605+1-45606) (sA i) (sB i) (sp i)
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
end PrimeAP.Th73

noncomputable section
namespace PrimeAP.ThrQ73
open CutSound.PagesQ9 PrimeAP.Th73

def P : Plan := ⟨22085,610231,45605,45606,1⟩
def seed128 : Nat := 340297775119759482671637292016588023583
theorem unit128 : EdgeG.Covers 128 22085 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7885000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999995411137) (vN := 7885074268536) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 659932 9491881812688 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 22085 659932 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 73 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 73 P 323 tlWf thWf :=
  ThrGen.o2_gen 73 P c 323 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ73
end
end

section
/-! Final interval checks for the cyclic group modulo 73. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 73 at mesh 22085. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue73

theorem cover : Edge.Covers 66255 1 (Edge.unit Pilot.Q73.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 73 (Cyclic.tab 73) SegCert.pm (SegCert.ck 73) Pilot.Q73.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 22085 1400009 1000000000 83066 374608 229480 0 0 249198 1373020 :=
  SegCert.window 1000000332 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 73).nc).map
    (fun x => S1DigQ.rowI 73 ((Cyclic.tab 73).res.getD x 0))).Perm Pilot.Q73.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 73 Pilot.Q73.seed 1000000001 83066 27 249198 1373020 374608 20
    Pilot.Q73.us Pilot.Q73.cfg Pilot.S73.s73 (Pilot.WordsP.hsOf Pilot.Q73.rs) (Pilot.Q73.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q73.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 73 66255 1000000001 83066 249198 1373020 374608 20
    Pilot.Q73.cfg Pilot.S73.s73 (Pilot.WordsP.hsOf Pilot.Q73.rs) Pilot.S73.l73 :=
  (SegCert.contexts (lw := 2016) (Pilot.Q73.rs.map Prod.snd) cover Pilot.S73.ok73 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q73.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 73 66255 1000000001 27 Pilot.Q73.cfg Pilot.Q73.us Pilot.S73.s73 :=
  (SegCert.contexts (lw := 2016) (Pilot.Q73.rs.map Prod.snd) cover Pilot.S73.ok73 check rfl).2

end PrimeAP.Glue73
end

namespace PrimeAP.SplitB73
open Pilot.Nd73

theorem hG73 : Pilot.ChainH.cstU 36 29 489707 406642 323577 240513 157447 74383 (fun cu =>
    Pilot.CheckP.bodyGT 36 29 25 81 29 489706 406640 323574 240509 157442 74377 cu
      (Pilot.Q73.wr 1) (Pilot.Q73.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q73.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB73

namespace PrimeAP.SplitRec73
open Pilot.Nd73

theorem plan : SplitRec.Plan Pilot.Check95.p73 pP 36 45611 2088 1944 29 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 2088 36 29 45611 pP.cs
    (SplitRecC2.obGs 36 29 25 406642 81 29 489706 406640 323574 240509 157442 74377 489707 323577 240513 157447 74383 (Pilot.Q73.wr 1) (Pilot.Q73.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 95244984 xGL4.val) (Pilot.CheckP.fldAt 0 95244984 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 1944 36 27 45611 pP.cs
    (SplitRecC2.obRt 1 36 27 489707 406642 323577 240513 157447 74383 false false false (Pilot.Q73.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88677000 xR1L4.val) (Pilot.CheckP.fldAt 0 88677000 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec73 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 73 Pilot.Check95.p73 (Cyclic.tab 73) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p73 (Pilot.Check95.p73.outs Pilot.Q73.o73) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 73).J,
        NdG.RecP Pilot.Check95.p73 Pilot.Q73.o73 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q73.wr 1).A) (B := (Pilot.Q73.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec73

noncomputable section
open CutSound

namespace PrimeAP.Inst73G

def D73 : CutSound.PDesc.PDesc :=
  ⟨22085, 1400009, 83066, 374608, 229480, 0, 0, 249198, 1373020, 36, 29, 9, 27, 9, 27, 81, 25, 2016,
   489707, 406642, 323577, 240513, 157447, 74383, 489706, 406640, 323574, 240509, 157442, 74377, 1944, 2088⟩

abbrev Box73 := WordPair.Box D73 Pilot.Q73.o73

theorem layout73 : WordPair.Layout 73 D73 Pilot.Check95.p73 Pilot.Q73.o73
    false false false false false false Pilot.Fw73.f0.val Pilot.Fw73.f1.val Pilot.Fw73.fT.val where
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

theorem inputs73 : WordPair.Inputs D73 Pilot.Q73.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q73.rs) Pilot.S73.l73 1044
    Pilot.Fw73.f0.val Pilot.Fw73.f1.val Pilot.Fw73.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw73.f0.property
  hF1 := Pilot.Fw73.f1.property
  hFT := Pilot.Fw73.fT.property

theorem lowCert73_of (hn : PrimeAP.BridgeP.NodeSoundP 7885000000000 Pilot.Check95.p73 Pilot.Q73.o73 323)
    (B : Box73) : PrimeAP.LowCert 7885000000000 73 :=
  WordPair.lowCert layout73 inputs73 Glue73.WC Glue73.TC Glue73.FC Glue73.T Glue73.perm
    rfl rfl (LongCert.mono LongQ73.longCert (by decide)) hn B

end PrimeAP.Inst73G

end

/-! Packed node certificates for modulus 73, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst73N
open NodeCert Pilot.Nd73 Pilot.Q73 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 73, XsP, R1P, ThrQ73.P, Th73.tlWf, Th73.thWf, pairs 36⟩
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem ran : NodePack.Run data 9 0 (jobs (NodePack.metaRows data 9)).length := by
  have hr := (NodePack.join (NodePack.join (NodePack.join (NodePack.one u0.property) (NodePack.join (NodePack.one u1.property) (NodePack.one u2.property)))
    (NodePack.join (NodePack.one u3.property) (NodePack.join (NodePack.one u4.property) (NodePack.one u5.property))))
    (NodePack.join (NodePack.join (NodePack.one u6.property) (NodePack.join (NodePack.one u7.property) (NodePack.one u8.property)))
    (NodePack.join (NodePack.one u9.property) (NodePack.join (NodePack.one u10.property) (NodePack.one u11.property)))))
  rw [show (jobs (NodePack.metaRows data 9)).length = 12 by decide +kernel]
  exact hr

set_option maxHeartbeats 4000000 in
theorem C73 : NdG.NdCtx 73 p73 (Cyclic.tab 73) pP ThrQ73.P 12 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p73 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 9) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p73.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p73.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o73.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p73.hs)
    [NdRec1G.RB p73 o73 (Cyclic.tab 73) 0, NdRec1G.RB p73 o73 (Cyclic.tab 73) 1] :=
  NdRec1G.box_of (p := p73) (o := o73) (t := Cyclic.tab 73) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o73).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o73).trans (wa 2))

theorem nodeSound73_r {Kc KA : ℕ}
    (C : NdG.NdCtx 73 p73 (Cyclic.tab 73) pP ThrQ73.P Kc KA)
    (hrec : Recs data p73 o73) :
    BridgeP.NodeSoundP 7885000000000 p73 o73 323 :=
  NodePack.sound data 9 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ73.o1 ThrQ73.o2

end PrimeAP.Inst73N
end

namespace PrimeAP
theorem low73 : LowCert 7885000000000 73 :=
  Inst73G.lowCert73_of (Inst73N.nodeSound73_r Inst73N.C73
    (SplitRec73.hrec73 Inst73N.C73)) ⟨SplitB73.hG73, SplitB73.pos2⟩
end PrimeAP
end

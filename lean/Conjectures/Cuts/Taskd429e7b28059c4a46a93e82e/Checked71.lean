import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N71
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 71. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th71
open Pilot Threshold

def c : Thr.Cst := ⟨22715,627638,79231650513670068210395274575,6080357344677799361564859432960,44144787456000,281474976710656000000000,331,1000000000,70⟩
def s3 : Nat := 1461523084426960629033437323925339247642512373337
def jb : Nat := 1412186
def row : Nat → Block
  | 0 => ⟨0,0,17693,997,160,0x81fef9d200bc81feba88005581fe6b4a006981fe5b42001681fe3b84002a81fe0b86004081fdfb82001581fd7b1000ac81fd6b02001581fd09cc008281fcb88a006c81fca842001681fc8784002b81fc7702001681fc148c008481fbe306004281fb904a006e81fb1bce009b81fac80a007081fab742001601fa84c6004481fa6304002d81fa3046004381f9ec48005b81f9ca44002d81f9b942001781f99704002e81f963c6004481f91f08005c81f8eb46004581f82c5600fe81f81ac2001881f78e5000bb81f77c82001881f6dd1200d481f6a786004881f671c6004781f6060c009081f5ab8a007981f59982001881f57504003081f562c2001981f53e84003081f50786004981f4870e00ac81f3f2d000c581f3a808006481f3378c009681f2d94a007e81f2674c009881f25442001981f22e44003381f1f4c6004c81f1475200e881f10d06004d81f0d2c6004e81f09806004e81f04988006981efe70a008381efd342001b81ef5c0c009f81eef80a008581eee402001b81eebbc4003581edc898014581edb402001b81ed8b44003681ed4d86005381ec7ed4011381ec164a008c81ebd746005481ebc242001c81eb8306005481eb58c4003881eb4382001d81eb03c6005581ead944003881ea434e00c881ea1844003a81e9c188007381e99644003a81e93f08007481e8fd46005881e8d144003b81e88f46005881e80a4c00b181e7b108007781e72a4c00b481e6a24c00b581e65e06005b81e63044003d81e61982001e81e5eb84003e81e5d482001e81e5614a009a81e4d58c00ba81e48f86005e81e47802001f81e44904003f81e3ea88007e81e3a346005f81e373c4003f81e35bc2002081e32c04004081e2838e00e081e20a4a00a281e12d92012681e0ca88008481e08006006481e03506006481de8622023e81de38c6006781de1f02002381dd834c00cf81dd4f04004681dd3502002381dd0084004681dcb186006981dc9702002381dc4786006a81dc1284004781dbf7c2002481db05d2014281da7e0a00b581d9d98c00dc81d986c6006e81d96b02002581d917c6006f81d8c3c6007081d88bc4004b81d7e28c00e181d77088009881d71ac6007381d6c446007381d6338a00c181d5bec8009c81d52b8a00c481d50e02002781d3c55601b781d36a86007981d30f06007a81d294c800a381d23846007b81d1db46007c81d19d04005381d17e02002981d13f44005481d022d2017b81cfc306008081cfa2c2002b81cf018a00d781cee102002b81ce3e0a00da81cddb46008381cdba42002c81cd144a00de81ccf2c2002c81cc8e46008681cc4ac4005a81cb7f0c00cd,0,⟨122194338035751,122194338035904,-152,-62129851,-62129697,154⟩⟩
  | 1 => ⟨0,17693,27618,2179,160,0x821c90c2000d821c5e0a0044821c5402000d821c170c0052821c02c4001b821bc54c0052821bbb42000d821b9c860029821b8804001b821b6906002a821b4a460029821b2b460029821b2102000e821a8fdc00c1821a510c0054821a46c2000e821a31c4001c821a2742000e0219c8d2007e8219b384001c82198948003882197404001d821949c80038821929c6002b8218e9cc00558218d484001c8218b486002b8218740c005682186942000e821853c4001d0218084e00650217d20a00488217c702000f021790ca004882177006002c82176502000e82172e4a00498216c094009382169f46002c82168944001d821646cc005982162546002d8215e24c00598215b588003c82159f44001d8215508e006982153a04001e82150cc8003d8214d40a004b8214c8c2000f821428dc00d682141d82000f8213fb06002e8213d886002e8213c144001f8213708e006c82132acc005c8212f08a004e8212c188003f82129e86002e82127b46002f8212404a004f02121cc6002f8212110200100211c9cc005f8211a646003082118e44001f82116a86003082113a8800408211168600308210fe8400208210aa4e007082104950008282103d020010821024c40020821000460031820ff4020010820faa8c0062020f92040021820f6d060031820f168e0074820efdc40021820ecc480042820e8e0a0053820e81820010820e42ca0054820e1d460032820e10c20011820df7840021820dc5080044820d9f460032820d85c40022820d79420011820d5fc40022820d39c60032820d13860033820ce0480045820cc6c40022820cba020011820c79ca0055820c1f4e0079020bde8a0056820bd1820012820bb7840022820b83480046820b1a90008c820b0d820011820abe4c006a820a2c5600c2820a044600368209f70200118209cec600368209b40400240209a682001282097e46003582093aca005a8208c0d200a302086ecc006d82080ece00808207f34400258207ca06003782079288004a82073f4c006f8207158600388206f98400258206974e008382066d060038820642c600398205edcc00718205c30600398205a684002682057bc6003982056d820013820550c40026820525c6003a8204c0ce008682049586003a82047884002782044cc6003a82043e42001382041286003b8203711600d78203624200148203098c00768202ebc400288202bf46003b82029286003c02028382001482025686003c8202388400288202298200148201b11000a0820174480051820155c400298201468200148200cc5000a382008ec8005282006086003e820041c4002981ff871800f9,0,⟨92383226573017,92383226573330,-310,-141087225,-141086911,314⟩⟩
  | 2 => ⟨0,27618,34412,3373,160,0x82307b02000a823020d80078823011c4001482300a42000a822ffb040014822fe486001e822faf8e0047822f898a0033822f8202000a822f3d52005b822f2686001f022f17040014822f0f82000a822f00040015822ee906001f022ebb0c003d822ea406001f822e9c42000a822e6e0c003e022e474a0033822e3f82000b822e2846001f822de252005d822dbb4a0034822da3c6001f822d8488002a022d6d06001f822d5d440015822d5582000b822d2e0a0034022cdf540069822cb78a0035822c97c8002b822c8006001f822c584a0035822c5042000b822c284a0035822c2042000b822c08460020822be00a0036822bd802000a822bafca0036822ba7c2000b822b7f8a0035822b7782000b822b5f460020822b36ca0037022afdce004b022aed840016822ad5060021022abc860020822a8b8c0042822a8342000b822a72c40016822a394e004c822a20860021822a10040016822a07c2000b8229c5d000588229940c004382297b06002182297282000b02296204001682294088002d8229278600218228e490005a8228cb4600218228c2c2000c82286616007b82284c86002282284402000c82282ac600218228114600228228004400178227f7c2000c8227c48c004482276656007d02272a0e00518227104600228226fec400178226cb0c00458226c242000c8226a8460023822696c4001782268e42000b8226740600238226628400180226488600228226140c00468225f0c8002f8225df4400180225bc08002f8225a1c600238225758a003b82256cc2000b82255b04001882251cce00530225024600238224f04400188224e782000c82249712006b82247c06002482246a04001882242b0e00548223fe0a003c8223f502000c8223d9c60025822375d6008582235a86002482233f06002582231a8800310222ff0600248222ec8400198222c7c800318222b5840019822299c600248222590e005782224684001882223d42000d8222054c004a8221bad0006482219ec6002582218286002682215d080032822140c6002582212dc4001a8221118600250220ebc800338220cf46002682209fca003f82209642000d822066ca003f02205d02000d82202d4a0040822023c2000c022007060027821ff3c40019821fd7060027821fcd42000d821fb0860026821f9d04001a821f9382000d821f630a0040821f46060027821f0bcc004e821ee4c80034821e7916008f821e6f02000e821e5b84001a821e5182000d821e3e04001a821e16880035821dc7500069021dbd42000e821d63d20077821d45c60028021d13ca0043821cf5860028821ceb82000d821c9ad0006c,0,⟨78103562017101,78103562017574,-448,-215534460,-215533986,474⟩⟩
  | 3 => ⟨0,34412,39580,4549,160,0x823f884a0028823f70480020823f64440010823f52460018023f2e4c0030823f28420008823f0a4a0028823f04420008823ef8040010823ef2020008823ee6040010823ed4060019823ecdc20008023ebbc60018823e9d8a0028823e3c600082823e1dca0028823e05480021823df9040010823de6c60019023de0820008823dd4440010823d849a006b823d78040010823d65860019823d5f820008823d3a4c0032823d2e040010823d27c20008823cf012004b823ce3840010823cdd420009823cca860019023cab8a0029023ca5420008823c860a002a823c73460019823c6d020008823c60440011823c4d860019023c47420009823c27ca002a823c21820008823c15040011823c02060019823be9080022823bd6060019823bc3060019823bb0060019023b571c0077823b50c20008823b44040011823b174e003c823af74a002b023ad10c0033823aca820008823ab746001a823aa406001a023a97040011823a708c0033823a6a020009823a5686001a823a2fcc0034023a0f4a002b8239e1ce003d8239d4c400118239ce4200098239c144001182398692004e82395f4c00358239450800238239244a002b823909c800248238fc8400118238ce8e003e8238ba86001a0238a6c6001b02386b12004f82385d840012823849c6001b823835c6001b82382186001a82381b0200098237f2cc00368237dec6001a8237d14400120237a24e003f823794c40012823779c800248237514c003602372f8a002d82371b06001b8237144200098236f24a002e8236eb8200098236d746001b8236c98400128236b506001b8236a086001c823670ce003f82366304001382365c020009823639ca002e82362546001b8236098800258235f506001c8235e70400128235e04200098235b6cc00378235940a002f82357f46001b02356a46001c02355586001c82354e8200098235248c003882350f86001c8234ec8a002f0234e58200090234a65200558234834a002f023458cc0038823451c200098234438400138234190c00398234120200098233fc86001d8233ee4400138233e74200098233d9040013823383580073823366c800260233584400138233260e004382331784001382330206001d8232fac2000a0232ec4400138232b9ce004382328e4c003b02327f84001382326288002782324cc6001d8232284a0031023220c200098232124400148231fc46001d8231f502000a8231df06001d8231d04400148231c902000a82318e10004e82314b92005902314402000a82313544001382311f06001e8231014800288230c5d0004f8230af46001e0230a7c2000a8230828a0032,0,⟨69345487809713,69345487810346,-570,-284352686,-284352052,634⟩⟩
  | 4 => ⟨0,39580,43734,5711,160,0x824ba9d00035824b95c8001b824b8bc4000d824b86c20007824b7cc4000d824b4ad40043824b31ca0021824b2cc20007824b13ca0022824b0e820006024af08c0028824ae644000e824ae1420007024ac80a0021824aa4ce002f824a9a84000e024a95820007824a774c0028824a5dca0022824a4e860014824a49820007824a300a0022824a2b020007824a118a0022824a020600140249f2c600158249e38600148249de4200078249cf0600140249c4c4000e8249a60c0029824977d2003e824958cc002982494448001c82491592003e82490b44000d8248fbc600158248f68200078248e70600150248d74600158248cd04000d8248c7c200078248bd44000e0248990e003182488e84000e02488942000782487986001502484016004c02483ac2000702483044000e82482b020007824810ca00238247fbc8001c8247f144000e8247c1d200408247bc8200070247a20a002302478cc8001c82478244000e82477246001602474d0e00318247328a002482471d48001c8247028a00248246f28600158246e28600158246d24600168246cd0200078246bd0600158246a20a002482469206001682467c88001c82466c46001682465c06001602465144000e82464c0200078246310a002482462b82000782460b0c002c02460044000e8245efc600168245df8600168245da4200078245c9c600168245b986001582459e4a002582456d12004182455748001d82454c44000f82453bc60016824525c8001d82451ac4000f8245154200078244d35800588244b7ca00250244b20200080244a704000e82449686001682448048001e8244648a002582445f0200078244434a002682442cc8001d82440b4c002d8243ef8a00258243e9c200088243cdca00250243c84200078243bd04000f8243ac460017024395c8001e824384c60016824374060017824368c4000f824357c6001682434148001f82430e520043824302c400100242cfd200448242ca0200078242b90600170242ad84000f024296c8001f02428586001702427a44000f8242690600178242410e003582421e8c002e82421304000f024201c600178241d94e00368241c80600170241b6c60017824199ca00278241940200088241770a002682417102000882415fc6001782415404001082414286001782413cc2000882412b46001782411f8400108240fc8c002f8240eb0600178240d388001f8240c20600188240b04600178240930a002782407b88002082406fc40010024069c2000702404c4a0028824017120047824005460017823fff420008823ff3440010023fc9ce0038823fb7c60018823fa6060017,0,⟨63301633771478,63301633772271,-680,-348395579,-348394785,794⟩⟩
  | 5 => ⟨0,43734,46919,6857,144,0x82551907001282551044000c82550c02000582550384000c8254f68600118254d80e00290254cf44000b8254be0800178254a40c0023825496c60012825489c6001102547cc6001182545592003582544cc4000b02543f86001282540b1800468254068200068253fdc4000c0253f08600118253e34600120253c90c00238253c48200068253bbc4000c8253ae86001182538f8e002a825386c4000b02538242000682537506001282536c04000c82535ec6001282534d08001782534444000c025336c60012025332420006825317cc002382530a46001282530144000c8252d95200368252b9ce002a8252b104000c8252960c002382529182000682528406001282527686001282526d84000c0252690200068252528a001e82524e0200068252378a001e82523302000682522586001282521c44000d82520a4800188251fcc600120251f384000c8251ef0200068251d88a001e8251c64800180251b88600138251af84000c8251ab02000682519d46001282519444000c82516b520037825166820006825158c6001202513d8c002582512fc6001282510b1000318250fd4600128250d3d200380250c60600120250b38800190250a586001282509c44000d025097c20006825072d0003182506e02000682504910003282504442000682502d0a001f8250110c002582500c42000702500304000c824ff5060013824fd44e002b024fa0d60045824f8e080019824f80060013824f7684000c824f68860013824f55880019824f3e0a0020824f2fc60013824f2b020006824f2184000d824f008e002c824ef2460013024ee4060013824eda84000c024ec788001a824eafca001f824e9cc8001a824e68560046824e63820006824e55060013824e384c0027824e2a060013024e1b860013024df5500033824df0420007824dd84a0020824dbb4c0026824d998e002d824d8fc4000d024d7c88001a824d72c4000d824d5f48001a824d50c60013024d4704000d024d38860014824d33820006824d29c4000d824d1b460014824d07c8001a824cf9060013824cea860014824ce0c4000d824cd2060013824ccd020007824cb48a0021824cafc20006024ca5c4000d824c661a0055824c57460014824c4d44000d024c3e860014824c39820007024c2ac60013824c120a0021824bf44c0028824bef420007824be0860013824bd1860014,0,⟨58807181110668,58807181111621,-780,-407980227,-407979273,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 46918 22715 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0xe58c0072a3803944b81c9bcc0e4bb40721f803902501c7a600e3aec071b2e038c2601c57e40e299a070edd0386d481c343c0e17b207079003832981c16d40e08ec07000e037e6e81bf0e00df5dc06fa48037b8281bd9740de4c406ef0603751f81ba3740dcc2a06e4ad03714781b7ed40dbc8c06dc1a036cf501b5be00da67a06d03803663281b252c0d8de406c55e03604a01aff180d7aae06bae2035c9d81ae19c0d686e06af1b03571f01ab20c0d53ca06a74003532e81a8ebc0d41f4069c67034ccf01a62bc0d2bba06930303471801a2d040d047e06813a033d83019df780ceb7c0671700337a1819ab680cc8320661cf03305401979580cb34606560e0329d20193fe80c9d7c06487f03239d01903300c77140638df0319ba018bd400c590a0628450311fa018785c0c3334061691030a8501835040c10f205fcf802fccb817df880be8e005e80302ef6201773840bb22005d33c02e8a18172d080b8a3a05bed302da00816c7240b560a05a66802d2098167d5c0b213c05810802bf2b815e3880aec380567cb02b26b0156f0c0aa4ba054be902a0f6814de380a6802052183028ed401446f00a12f604ea630270658136f7409a37204cc810260df812ab58093082048b1c023b0a8117d00088c8e043d6702106d810038007d264000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 46919 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 46919 0 0 [(b0,0),(b1,17693),(b2,27618),(b3,34412),(b4,39580),(b5,43734)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 46919 (word i)
noncomputable def thWf (i : Nat) := high 46919 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 20413671431358154950 s3 22715 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 46918 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 46919 * sg i else 46918+1-46919) (sA i) (sB i) (sp i)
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
end PrimeAP.Th71

noncomputable section
namespace PrimeAP.ThrQ71
open CutSound.PagesQ9 PrimeAP.Th71

def P : Plan := ⟨22715,627638,46918,46919,1⟩
def seed128 : Nat := 340297347764314543897736951534123320754
theorem unit128 : EdgeG.Covers 128 22715 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7889000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999971620552) (vN := 7889075813796) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 678652 9447974384405 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 22715 678652 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 71 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 71 P 331 tlWf thWf :=
  ThrGen.o2_gen 71 P c 331 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ71
end
end

section
/-! Final interval checks for the cyclic group modulo 71. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 71 at mesh 22715. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue71

theorem cover : Edge.Covers 68145 1 (Edge.unit Pilot.Q71.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 71 (Cyclic.tab 71) SegCert.pm (SegCert.ck 71) Pilot.Q71.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 22715 1400024 1000000000 85435 385294 236027 1 2 256306 1412187 :=
  SegCert.window 1000000727 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 71).nc).map
    (fun x => S1DigQ.rowI 71 ((Cyclic.tab 71).res.getD x 0))).Perm Pilot.Q71.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 71 Pilot.Q71.seed 1000000001 85435 27 256306 1412187 385294 20
    Pilot.Q71.us Pilot.Q71.cfg Pilot.S71.s71 (Pilot.WordsP.hsOf Pilot.Q71.rs) (Pilot.Q71.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q71.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 71 68145 1000000001 85435 256306 1412187 385294 20
    Pilot.Q71.cfg Pilot.S71.s71 (Pilot.WordsP.hsOf Pilot.Q71.rs) Pilot.S71.l71 :=
  (SegCert.contexts (lw := 1960) (Pilot.Q71.rs.map Prod.snd) cover Pilot.S71.ok71 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q71.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 71 68145 1000000001 27 Pilot.Q71.cfg Pilot.Q71.us Pilot.S71.s71 :=
  (SegCert.contexts (lw := 1960) (Pilot.Q71.rs.map Prod.snd) cover Pilot.S71.ok71 check rfl).2

end PrimeAP.Glue71
end

namespace PrimeAP.SplitB71
open Pilot.Nd71

theorem hG71 : Pilot.ChainH.cstU 35 29 503689 418255 332821 247388 161953 76520 (fun cu =>
    Pilot.CheckP.bodyGT 35 29 25 81 29 503688 418253 332818 247384 161948 76514 cu
      (Pilot.Q71.wr 1) (Pilot.Q71.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q71.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB71

namespace PrimeAP.SplitRec71
open Pilot.Nd71

theorem plan : SplitRec.Plan Pilot.Check95.p71 pP 35 46924 2030 1890 29 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 2030 35 29 46924 pP.cs
    (SplitRecC2.obGs 35 29 25 418255 81 29 503688 418253 332818 247384 161948 76514 503689 332821 247388 161953 76520 (Pilot.Q71.wr 1) (Pilot.Q71.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 95264680 xGL4.val) (Pilot.CheckP.fldAt 0 95264680 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 1890 35 27 46924 pP.cs
    (SplitRecC2.obRt 1 35 27 503689 418255 332821 247388 161953 76520 false false true (Pilot.Q71.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88695320 xR1L4.val) (Pilot.CheckP.fldAt 0 88695320 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec71 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 71 Pilot.Check95.p71 (Cyclic.tab 71) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p71 (Pilot.Check95.p71.outs Pilot.Q71.o71) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 71).J,
        NdG.RecP Pilot.Check95.p71 Pilot.Q71.o71 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q71.wr 1).A) (B := (Pilot.Q71.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec71

noncomputable section
open CutSound

namespace PrimeAP.Inst71G

def D71 : CutSound.PDesc.PDesc :=
  ⟨22715, 1400024, 85435, 385294, 236027, 1, 2, 256306, 1412187, 35, 29, 9, 27, 9, 27, 81, 25, 1960,
   503689, 418255, 332821, 247388, 161953, 76520, 503688, 418253, 332818, 247384, 161948, 76514, 1890, 2030⟩

abbrev Box71 := WordPair.Box D71 Pilot.Q71.o71

theorem layout71 : WordPair.Layout 71 D71 Pilot.Check95.p71 Pilot.Q71.o71
    false false true true false false Pilot.Fw71.f0.val Pilot.Fw71.f1.val Pilot.Fw71.fT.val where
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

theorem inputs71 : WordPair.Inputs D71 Pilot.Q71.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q71.rs) Pilot.S71.l71 1015
    Pilot.Fw71.f0.val Pilot.Fw71.f1.val Pilot.Fw71.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw71.f0.property
  hF1 := Pilot.Fw71.f1.property
  hFT := Pilot.Fw71.fT.property

theorem lowCert71_of (hn : PrimeAP.BridgeP.NodeSoundP 7889000000000 Pilot.Check95.p71 Pilot.Q71.o71 331)
    (B : Box71) : PrimeAP.LowCert 7889000000000 71 :=
  WordPair.lowCert layout71 inputs71 Glue71.WC Glue71.TC Glue71.FC Glue71.T Glue71.perm
    rfl rfl (LongCert.mono LongQ71.longCert (by decide)) hn B

end PrimeAP.Inst71G

end

/-! Packed node certificates for modulus 71, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst71N
open NodeCert Pilot.Nd71 Pilot.Q71 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 71, XsP, R1P, ThrQ71.P, Th71.tlWf, Th71.thWf, pairs 35⟩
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
theorem C71 : NdG.NdCtx 71 p71 (Cyclic.tab 71) pP ThrQ71.P 12 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p71 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 9) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p71.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p71.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o71.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p71.hs)
    [NdRec1G.RB p71 o71 (Cyclic.tab 71) 0, NdRec1G.RB p71 o71 (Cyclic.tab 71) 1] :=
  NdRec1G.box_of (p := p71) (o := o71) (t := Cyclic.tab 71) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o71).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o71).trans (wa 2))

theorem nodeSound71_r {Kc KA : ℕ}
    (C : NdG.NdCtx 71 p71 (Cyclic.tab 71) pP ThrQ71.P Kc KA)
    (hrec : Recs data p71 o71) :
    BridgeP.NodeSoundP 7889000000000 p71 o71 331 :=
  NodePack.sound data 9 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ71.o1 ThrQ71.o2

end PrimeAP.Inst71N
end

namespace PrimeAP
theorem low71 : LowCert 7889000000000 71 :=
  Inst71G.lowCert71_of (Inst71N.nodeSound71_r Inst71N.C71
    (SplitRec71.hrec71 Inst71N.C71)) ⟨SplitB71.hG71, SplitB71.pos2⟩
end PrimeAP
end

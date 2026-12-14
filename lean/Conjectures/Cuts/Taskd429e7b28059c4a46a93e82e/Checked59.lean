import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N59
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 59. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th59
open Pilot Threshold

def c : Thr.Cst := ⟨27415,757504,79231052523657377028167481820,5052691314591410737075024035840,44144787456000,281474976710656000000000,344,1000000000,58⟩
def s3 : Nat := 1461519407536051139635672601981192575181231781439
def jb : Nat := 1704384
def row : Nat → Block
  | 0 => ⟨0,0,21354,997,160,0x8268b3d200e48268678800668268080a007f8267f4c2001a8267ce44003382679486004d82678102001a8266e61000cf8266d282001a82665d4c009c8265fb4a00838265e782001a8265c00400358265ac42001a8265354c009f8264f986004f826495ca00858264090e00bc8263a40a008782638fc2001b026352c6005182632a0400368262ecc6005282629ac8006d826271c4003782625d02001c826233c400378261f5c600528261a308006f82616486005382607e160133826068c2001d825fbf5000e2825faa02001c825ee9920101825ea9060056825e68060056825de60c00ae825d78ca0091825d62c2001e825d3704003a825d2102001d825cf504003b825cb2c60058825c178e00cf825b64d000ef825b0ac80078825a82cc00b5825a110a00988259878c00b782597082001f82594284003d8258fd46005c82582bd201188257e586005d82579f06005e82575846005f8256f9c8007e825682ca009e82566ac200208255db0c00c08255624a00a182554a0200208255198400418253f41801878253db4200218253aa04004282535f86006382526614014d8251e80a00a882519c0600658251828200228251364600668251034400448250e982002282509cc60067825069440044824fb44e00f2824f80440045824f17c8008b824ee3440046824e7a08008d824e2ac60069824df5c40047824da606006a824d058c00d6824c99c80090824bf70c00d9824b530c00db824b00c6006d824ac984004a824aadc20025824a7684004a824a5ac200258249cf8a00b98249270c00e18248d24600718248b602002682487d44004b82480b4800988247b546007382477bc4004d82475f02002682472544004d82465a0e010f8245c78a00c38244bd520163824445c800a08243ebc600788243914600788241896202b682412c06007c82410cc2002a8240510c00fa824012040054823ff242002a823fb3040055823f53c6007f823f33c2002a823ed3c60080823e93c40056823e7382002b823d4f920185823cab8a00db823be50c0108823b81460085823b5fc2002d823afb060086823a96060087823a5244005a823985cc01118238fc8800b7823894c6008a82382c86008b82377dca00e98236f0c800bc82363f4a00ed82361b82003082348ed602118234214600928233b306009382331f4800c58232afc6009482323f8600968231f48400648231cec2003282318344006582302c1201ca822fb846009a822f91820034822ececa0103822ea7820035822de28a0106822d6b86009f822d43c20035822c7b4a010b822c53020036822bd98600a2822b8844006c822a924c00f7,0,⟨123000664061181,123000664061334,-152,-75000452,-75000298,154⟩⟩
  | 1 => ⟨0,21354,33462,2179,160,0x828c76900082828c6a420010828c2d0a0052828c20c20010828bd74c0062828bbec40021028b99c60031828b74c60031828b68820011828b43460031828b2a840021828b05460032828ae0060032828abac60031828aae4200118289ff1c00ea8289b38c00648289a6c2001182898d84002282898102001102890ed200988288f54400228288c24800448288a8c4002282887588004482884f0600348288020c00668287e80400238287c1460034828773cc0067828766c2001182874cc400230286f18e007a0286b00a00578286a3020011828639d0008d82862cc200118285ea8a00588285661400b182853e0600358285234400248284d30c006b8284aac6003602847508004782845a040024828424080048828408c400258283a9ce007e82838e840025828358080048828313ca005b8283060200138282451c010182823742001282820dc600388281e40600378281c80400268281668e00828281124c00708280cc0a005e82809388004b82806906003982803e860038827ff74a005f027fcc860039827fbe420013027f688c0073827f3d460039827f20840027827ef5460039827ebb88004d827e9046003a827e73440027827e0d4e0088827d9850009c827d89820013827d6c440027827d4006003b827d31420014827cd8cc0076827c8e8a0063827c264e008b827c08440028827bcc480050827b814a0064827b72020014827b26ca0065827af946003c827aea020015827acbc40028827a8ec80051827a6106003d827a42840029827a33420014827a148400298279e686003e8279b886003d82797ac8005282795bc4002a82794c4200148278feca0068827891ce00910278438a0068827833c2001582781484002a8277d58800548277571000a98277474200158276e7cc007f8276379600eb8276074600408275f74200168275c6c600408275a644002c8275658800568275140a006d827480d200c402741e0c00848273aa0e009a827388c4002d827356c600428273140800598272af8c008682727d06004482725b44002d8271e4ce009e8271b1c6004482717ec600448271180c00898270e4c600448270c244002e82708e86004582707d42001782705ac4002e827026c60045826fad0e00a3826f78860046826f5584002e826f21060046826f0f420018826eda860046826e17d60104826e06020018826d9acc008f826d7704002f826d41060048826d0b060048026cf9020018826cc2c60049826c9e840030826c8c820018826bfad000c2826bb1c80062826b8d040031826b7a820018826ae71000c5826a9cc80063826a6506004a826a3fc4003282695e98012c,0,⟨93189552598447,93189552598760,-310,-170295025,-170294711,314⟩⟩
  | 2 => ⟨0,33462,41604,3389,160,0x2a4a982000c82a47c4a003c82a47342000c82a40698009182a3f444001882a3eb42000c82a3d904001982a3bdc6002482a37dce005582a34fca003e82a346c2000c82a2f412006e82a2d846002502a2c5c4001982a2bc82000c82a2aa04001982a28e46002502a256cc004a82a23ac6002582a23182000c82a1f98c004b02a1cb0a003e82a1c182000d82a1a586002582a15112007182a1220a003e82a105c6002682a0e008003202a0c386002682a0b084001a82a0a702000c02a08a86002682a07784001a829fe89e00be829fc2480033829fa5860027829f758a0040829f6bc2000d829f3b8a0040829f3202000d829f15060026829ee48a0041829edac2000d829eaa4a0041829ea082000d829e700a0040829e6642000d829e48c60028829e180a0041029dd34e005b029dbfc4001a829da2460028029d84c60027829d498c004f829d3f82000d829d2bc4001b829ce64e005c829cc8860028829cb484001b829caa82000d829c5ad0006a829c1e8c0051829c00860028829bf682000d029be244001b829bba080036829b9bc60028829b4ad0006c829b2c860028829b2242000e829ab2560095829a93860029829a8942000e829a6a860029829a4bc60029829a3744001b829a2d02000e8299ef4c005282997d960098829915d4008a829900c4001c8298c24c00548298b7c2000e82989846002a82988344001c829878c2000e82985946002a82984444001c02982486002a8297e54c00548297bb0800398297a5c4001c02977b48003982975b46002a8297260a004782971b42000f82970604001c8296bb0e006402969ac6002b82968544001d82967a82000e8296199200818295f906002c8295e344001d8295974e0065829560ca004982955602000e02954004001d82953542000f8294bc9600a182949b86002c82947a86002c82944e48003b02942d06002c829416c4001e8293ea88003b8293d444001d8293b2c6002d829364ce006882934e44001e82934342000f8292ffcc005a8292a5d00078829283c6002d829261c6002d82923488003d82921286002d8291fbc4001e8291d986002e8291898e006b8291504a004c829144c2000f82910b4a004d0290ffc2000f8290c60a004d8290ba820010029097c6002e82908084001f82905dc6002e82905242001082902f46002e82901804001f82900c420010828fd20a004e828faec6002f828f688c005d828f3988003f828eb79600ad828eab820010828e93c40020828e88020010828e7044001f828e40880040828de110007f028dd5020010828d68d20091828d44860030028d084a0050828ce3c60031828cd7c20010,0,⟨78700516573652,78700516574125,-450,-261445810,-261445336,474⟩⟩
  | 3 => ⟨0,41604,47893,4561,160,0x82b6d754006082b6c1c6001c82b69dca003082b680c8002782b67284001382b65cc6001d02b6314c003a82b62a02000a82b605ca003082b5fe82000a82b5f004001382b5e882000a82b5da04001382b5c446001d82b5bd02000a02b5a706001d82b5828a003102b54f4e004482b50d12005982b4e84a003182b4cac8002782b4bc04001482b4a606001d02b49e82000a82b48fc4001482b42f5a008082b42084001482b40a06001e82b40282000a82b3d5cc003c82b3c704001382b3bf82000a82b37c12005a82b36d04001482b36582000a82b34f06001e02b3298a003202b321c2000b82b2fc4a003282b2e586001e82b2de02000a82b2cec4001482b2b846001e02b2b082000b82b28aca003282b28302000a82b273c4001582b25d06001e82b23e88002982b227c6001e82b210c6001f82b1fa06001e02b18edc008f82b18702000a82b177c4001582b141ce004882b11b4a003302b0eccc003e82b0e502000a82b0cdc6001f82b0b686001f02b0a704001582b0784c003e82b07082000b82b05906001f82b02a4c003e82afcc58007e82afbc84001582afb4c2000a82afa504001582af5e12005f82af2e8c003f82af0f08002a02aef706002082aee744001582aec788002a82aeb784001682ae7fce004a82ae67c6002002ae4fc6002002ae07d2006082adf7c4001582addf86002182adc786002082adaf46002082ada742000b82ad76cc004082ad5e86002182ad4e44001502ad158e004c82ad0544001682ace4c8002b82acb3cc004102ac8b0a003782ac7286002082ac6a42000b82ac414a003782ac3902000b82ac2046002182ac1004001682abf746002182abde86002182aba4ce004d82ab9444001682ab8bc2000b82ab628a003782ab4986002182ab2848002d82ab0f46002182aafec4001682aaf642000b82aac44c004382aa9a4a003882aa8146002102aa4ecc004482aa4682000b82aa140c004382a9fa86002282a9d04a003802a9c7c2000c02a97b92006582a9510a003902a91e0c004482a91542000c82a90444001682a8d10c004582a8c882000b82a8aec6002282a89d84001782a89502000c82a883c4001782a81c58008a02a813c2000b82a7f9c6002302a7e844001782a7abce005182a79a44001782a78046002382a77782000b02a76604001882a7290e005182a6f44c004602a6e2c4001882a6bfc8002e82a6a546002482a6794a003a82a65ec6002482a64446002382a63b82000c82a62106002382a60f44001882a60642000c82a5bf50005e82a56f12006b02a56602000c82a55444001882a53946002482a51588003082a4cd90006082a4b2860024,0,⟨69950779996778,69950779997411,-572,-344512061,-344511427,634⟩⟩
  | 4 => ⟨0,47893,52926,5737,160,0x2c5cbc6001882c5bfc4001082c59bcc003082c595c2000882c58406001882c57206001882c54210004082c529c8002082c51dc4001082c517c2000882c50bc4001082c4cf54005182c4b10a002882c4ab02000882c48cca002882c486c2000802c4624c003182c45604001082c45002000802c4318a002982c4070e003982c3fac4001002c3f482000882c3d00c003182c3b14a002982c39ec6001982c398c2000882c37a0a002982c37402000882c3550a002982c342c6001882c31dcc003282c31782000882c30506001902c2f884001082c2d38c003282c29b92004a82c2764c003282c25d48002182c22552004b82c218c4001182c20606001982c1ffc2000882c1ed06001902c1da06001982c1cd84001182c1c742000882c1bac4001102c18ece003b82c18204001102c17bc2000882c168c6001902c12396005d02c11d02000802c11084001182c10a02000982c0ea4a002a82c0d108002282c0c444001182c08b12004c82c08482000902c064ca002a82c03e4c003382c02b06001a02bffe4e003c82bfde0a002b82bfc488002282bfa44a002b82bf90c6001a82bf7d86001982bf6a06001a82bf6382000982bf5046001a82bf2fca002b82bf1c46001a82bf0288002282beef06001a02bee204001282bedb42000982bec7c6001a82bea74a002b82bea0c2000982be798c003402be6c84001182be58c6001b82be4506001a82be3e82000982be2ac6001a82be1746001a82bdf64a002c82bdbb12004f82bda088002382bd9344001282bd7f86001a82bd6508002482bd57c4001182bd5102000982bd0158006b82bce00a002c02bcd942000902bccbc4001282bcb7c6001b82bc9d08002382bc7b8a002d82bc74c2000982bc534a002d82bc3888002382bc100c003682bbee4a002d82bbe782000982bbc5ca002d82bbb186001b82bb9d06001c02bb8208002482bb6d86001b82bb5946001b82bb4b84001282bb3746001b82bb1c08002582bade92005282bad0c4001202ba9312005282ba8c42000982ba7786001c02ba69c4001202ba4e48002502ba3986001c82ba170a002e82b9e6ce004082b9bd0c003882b9af44001202b99a46001c82b969ce004182b954c6001c02b946c4001202b93fc2000a82b91d0a002e82b91602000982b8f30a002f82b8ebc2000a82b8d6c6001c82b8c8c4001282b8b3c6001c82b8acc2000a82b89786001c82b88984001382b85f4c003882b84a06001c82b82dc8002682b81886001c82b80346001d82b7dfca002f82b7c348002682b7b544001302b7ae02000902b78a8a003082b74a12005682b734c6001c82b72d82000a82b71f440013,0,⟨63800728730523,63800728731316,-684,-423217526,-423216732,794⟩⟩
  | 5 => ⟨0,52926,56703,6893,144,0x82d0e385000f82d0d3c6001502d0c984000d82d0a50e003182d09a84000e82d09542000782d08ac4000e82d07b46001582d0568e003102d04c04000e82d03708001c82d0178c002a82d007c6001582cff806001502cfe846001582cfb8d2003f82cfae44000e02cf9e86001582cf5f18005582cf59c2000782cf4f04000e02cf3f06001582cf2f46001502cf2a02000782cf0a0c002b82ceff44000e82ceef46001682ceca0e003182cebf44000f02ceba02000782ceaa06001582ce9f44000e82ce8f46001682ce79c8001c82ce6f04000f02ce5f06001502ce5982000782ce394c002b82ce2946001682ce1e84000e82cdee12004182cdc84e003282cdbd44000f02cdad06001582cd9cc6001682cd9782000782cd8746001682cd7706001582cd6c04000f02cd6682000782cd4b8a002482cd4602000882cd2aca002482cd2542000782cd1506001682cd0a04000f82ccf448001d82cce3c6001602ccd904000e82ccd382000782ccb80a002582cca248001d82cc86ca002582cc8142000782cc70c6001682cc65c4000f82cc3452004282cc2ec2000782cc1e06001602cbfd0c002c82cbec86001682cbc010003c82cbaf86001682cb7d92004202cb6cc6001702cb5688001d02cb45c6001782cb3a84000f02cb3502000782cb0850003c82cb02c2000782cad610003c82cad042000782cab44a002602ca9dc8001e82ca9284000f82ca8cc2000702ca8184000f82ca70c6001782ca494e003402ca0b16005382c9f448001f82c9e346001682c9d804000f82c9c706001782c9b048001e82c993ca002682c98286001782c97d02000882c97184000f82c9498e003582c93846001702c92746001782c91bc4000f02c90a86001702c904c2000882c8e80a002682c8d108001f82c891d6005482c88c02000882c87ac6001782c8580c002e82c846c6001702c83546001802c806d0003e82c80102000782c7e40a002782c7c10c002f82c7984e003682c78c84001002c77548001f82c76984000f82c75208002082c74086001702c734c4001002c72306001782c71d42000882c71184001082c6ffc6001782c6e848002082c6d6c6001782c6c506001882c6b944000f82c6a786001882c6a182000882c6840a002782c67e02000802c67244001082c6251a006782c61346001882c60744001002c5f586001782c5ef82000802c5dd860018,0,⟨59059765487608,59059765488561,-790,-499488533,-499487579,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 56702 27415 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0x1150b008a5be0451e3022872c1140f0089bc9044ce08225ed8112cb008939704480e82235381117c80884ba0441a30220a3011022a087bea043d36021e6b010f0560872da043780021b8e410d956086be20433f98219c9c10c4b4085e4c042c440215b7410a7020851cf0427a08212f40109428084776042269021051010798808391f041a40820c30c105bda082c0604131f02095141044aa081f5e040eb0020717c102ea408112704080e82038181015ba0807ac04034d0200d7810003207fa9403fb9c81fd8600fe56007ef3f03f4b681f97880fb60607d9c803e92581f39f00f97d607c6ba03e20c81efb1c0f6d4007b3dd03d93c81ebeb00f540007a5ad03d16181e795c0f39b607955003c9e401e30180f0b5a07827403bdf501ddbb00ee718076e6c03b49b01d88840eb96e07590e03ab9a81d37400e9016073a28039b0a01cd0140e5fb80720dd038ada81c4db80e1da60707ca0382b481bf8a40ded7e06ef2803710c81b7dac0dae8006d1b003676f81b24a00d6ec606a4930350aa81a6af40d2eca06861e034146019de600cd882066477032c350192f980c8f3a06314b03165181879000c289405eec402f19781774f00ba1fe05cab202dedb816883c0b1746057bc502b13201565e00a8dac0528b2027dc401353bc0970b6000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 56703 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 56703 0 0 [(b0,0),(b1,21354),(b2,33462),(b3,41604),(b4,47893),(b5,52926)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 56703 (word i)
noncomputable def thWf (i : Nat) := high 56703 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 16963473442959593550 s3 27415 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 56702 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 56703 * sg i else 56702+1-56703) (sA i) (sB i) (sp i)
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
end PrimeAP.Th59

noncomputable section
namespace PrimeAP.ThrQ59
open CutSound.PagesQ9 PrimeAP.Th59

def P : Plan := ⟨27415,757504,56702,56703,1⟩
def seed128 : Nat := 340294779416766700645121005229886592509
theorem unit128 : EdgeG.Covers 128 27415 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7911000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999983808515) (vN := 7911105996973) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 818302 9185947341661 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 27415 818302 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 59 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 59 P 344 tlWf thWf :=
  ThrGen.o2_gen 59 P c 344 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ59
end
end

section
/-! Final interval checks for the cyclic group modulo 59. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 59 at mesh 27415. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue59

theorem cover : Edge.Covers 82245 1 (Edge.unit Pilot.Q59.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 59 (Cyclic.tab 59) SegCert.pm (SegCert.ck 59) Pilot.Q59.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 27415 1400003 1000000000 103113 465016 284863 0 0 309339 1704385 :=
  SegCert.window 1000000016 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 59).nc).map
    (fun x => S1DigQ.rowI 59 ((Cyclic.tab 59).res.getD x 0))).Perm Pilot.Q59.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 59 Pilot.Q59.seed 1000000001 103113 27 309339 1704385 465016 20
    Pilot.Q59.us Pilot.Q59.cfg Pilot.S59.s59 (Pilot.WordsP.hsOf Pilot.Q59.rs) (Pilot.Q59.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q59.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 59 82245 1000000001 103113 309339 1704385 465016 20
    Pilot.Q59.cfg Pilot.S59.s59 (Pilot.WordsP.hsOf Pilot.Q59.rs) Pilot.S59.l59 :=
  (SegCert.contexts (lw := 1624) (Pilot.Q59.rs.map Prod.snd) cover Pilot.S59.ok59 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q59.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 59 82245 1000000001 27 Pilot.Q59.cfg Pilot.Q59.us Pilot.S59.s59 :=
  (SegCert.contexts (lw := 1624) (Pilot.Q59.rs.map Prod.snd) cover Pilot.S59.ok59 check rfl).2

end PrimeAP.Glue59
end

namespace PrimeAP.SplitB59
open Pilot.Nd59

theorem hG59 : Pilot.ChainH.cstU 29 29 607983 504871 401759 298648 195535 92424 (fun cu =>
    Pilot.CheckP.bodyGT 29 29 25 81 29 607982 504869 401756 298644 195530 92418 cu
      (Pilot.Q59.wr 1) (Pilot.Q59.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q59.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB59

namespace PrimeAP.SplitRec59
open Pilot.Nd59

theorem plan : SplitRec.Plan Pilot.Check95.p59 pP 29 56708 1682 1566 29 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 1682 29 29 56708 pP.cs
    (SplitRecC2.obGs 29 29 25 504871 81 29 607982 504869 401756 298644 195530 92418 607983 401759 298648 195535 92424 (Pilot.Q59.wr 1) (Pilot.Q59.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 95390280 xGL4.val) (Pilot.CheckP.fldAt 0 95390280 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 1566 29 27 56708 pP.cs
    (SplitRecC2.obRt 1 29 27 607983 504871 401759 298648 195535 92424 false false false (Pilot.Q59.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88812152 xR1L4.val) (Pilot.CheckP.fldAt 0 88812152 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec59 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 59 Pilot.Check95.p59 (Cyclic.tab 59) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p59 (Pilot.Check95.p59.outs Pilot.Q59.o59) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 59).J,
        NdG.RecP Pilot.Check95.p59 Pilot.Q59.o59 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q59.wr 1).A) (B := (Pilot.Q59.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec59

noncomputable section
open CutSound

namespace PrimeAP.Inst59G

def D59 : CutSound.PDesc.PDesc :=
  ⟨27415, 1400003, 103113, 465016, 284863, 0, 0, 309339, 1704385, 29, 29, 9, 27, 9, 27, 81, 25, 1624,
   607983, 504871, 401759, 298648, 195535, 92424, 607982, 504869, 401756, 298644, 195530, 92418, 1566, 1682⟩

abbrev Box59 := WordPair.Box D59 Pilot.Q59.o59

theorem layout59 : WordPair.Layout 59 D59 Pilot.Check95.p59 Pilot.Q59.o59
    false false true false false false Pilot.Fw59.f0.val Pilot.Fw59.f1.val Pilot.Fw59.fT.val where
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

theorem inputs59 : WordPair.Inputs D59 Pilot.Q59.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q59.rs) Pilot.S59.l59 841
    Pilot.Fw59.f0.val Pilot.Fw59.f1.val Pilot.Fw59.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw59.f0.property
  hF1 := Pilot.Fw59.f1.property
  hFT := Pilot.Fw59.fT.property

theorem lowCert59_of (hn : PrimeAP.BridgeP.NodeSoundP 7911000000000 Pilot.Check95.p59 Pilot.Q59.o59 344)
    (B : Box59) : PrimeAP.LowCert 7911000000000 59 :=
  WordPair.lowCert layout59 inputs59 Glue59.WC Glue59.TC Glue59.FC Glue59.T Glue59.perm
    rfl rfl (LongCert.mono LongQ59.longCert (by decide)) hn B

end PrimeAP.Inst59G

end

/-! Packed node certificates for modulus 59, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst59N
open NodeCert Pilot.Nd59 Pilot.Q59 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 59, XsP, R1P, ThrQ59.P, Th59.tlWf, Th59.thWf, pairs 29⟩
def u0 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 0) = true} := ⟨(), by decide +kernel⟩
def u1 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 1) = true} := ⟨(), by decide +kernel⟩
def u2 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 2) = true} := ⟨(), by decide +kernel⟩
def u3 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 3) = true} := ⟨(), by decide +kernel⟩
def u4 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 4) = true} := ⟨(), by decide +kernel⟩
def u5 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 5) = true} := ⟨(), by decide +kernel⟩
def u6 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 6) = true} := ⟨(), by decide +kernel⟩
def u7 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 7) = true} := ⟨(), by decide +kernel⟩
def u8 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 8) = true} := ⟨(), by decide +kernel⟩
def u9 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 9) = true} := ⟨(), by decide +kernel⟩
def u10 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 10) = true} := ⟨(), by decide +kernel⟩
def u11 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 11) = true} := ⟨(), by decide +kernel⟩
def u12 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 12) = true} := ⟨(), by decide +kernel⟩
def u13 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 13) = true} := ⟨(), by decide +kernel⟩
def u14 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 14) = true} := ⟨(), by decide +kernel⟩
def u15 : {_u : Unit // NodePack.verify data 8 (NodePack.atJob data 8 15) = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem ran : NodePack.Run data 8 0 (jobs (NodePack.metaRows data 8)).length := by
  have hr := (NodePack.join (NodePack.join (NodePack.join (NodePack.join (NodePack.one u0.property) (NodePack.one u1.property)) (NodePack.join (NodePack.one u2.property) (NodePack.one u3.property)))
    (NodePack.join (NodePack.join (NodePack.one u4.property) (NodePack.one u5.property)) (NodePack.join (NodePack.one u6.property) (NodePack.one u7.property))))
    (NodePack.join (NodePack.join (NodePack.join (NodePack.one u8.property) (NodePack.one u9.property)) (NodePack.join (NodePack.one u10.property) (NodePack.one u11.property)))
    (NodePack.join (NodePack.join (NodePack.one u12.property) (NodePack.one u13.property)) (NodePack.join (NodePack.one u14.property) (NodePack.one u15.property)))))
  rw [show (jobs (NodePack.metaRows data 8)).length = 16 by decide +kernel]
  exact hr

set_option maxHeartbeats 4000000 in
theorem C59 : NdG.NdCtx 59 p59 (Cyclic.tab 59) pP ThrQ59.P 10 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p59 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 8) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p59.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p59.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o59.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p59.hs)
    [NdRec1G.RB p59 o59 (Cyclic.tab 59) 0, NdRec1G.RB p59 o59 (Cyclic.tab 59) 1] :=
  NdRec1G.box_of (p := p59) (o := o59) (t := Cyclic.tab 59) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o59).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o59).trans (wa 2))

theorem nodeSound59_r {Kc KA : ℕ}
    (C : NdG.NdCtx 59 p59 (Cyclic.tab 59) pP ThrQ59.P Kc KA)
    (hrec : Recs data p59 o59) :
    BridgeP.NodeSoundP 7911000000000 p59 o59 344 :=
  NodePack.sound data 8 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ59.o1 ThrQ59.o2

end PrimeAP.Inst59N
end

namespace PrimeAP
theorem low59 : LowCert 7911000000000 59 :=
  Inst59G.lowCert59_of (Inst59N.nodeSound59_r Inst59N.C59
    (SplitRec59.hrec59 Inst59N.C59)) ⟨SplitB59.hG59, SplitB59.pos2⟩
end PrimeAP
end

import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N97
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 97. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th97
open Pilot Threshold

def c : Thr.Cst := ⟨16560,457569,79232946968051600975890632876,8306967076531641381292836126720,44144787456000,281474976710656000000000,333,1000000000,96⟩
def s3 : Nat := 1461531055936913074426844825008200261126062239317
def jb : Nat := 1029531
def row : Nat → Block
  | 0 => ⟨0,0,12899,997,160,0x817484d2008981745688003e81741cca004d81741142000f8173fa04001f8173d706002f8173cb82000f81736dd0007d81736202001081731b4c005e8172dfca004f8172d40200108172bc0400208172b04200108172684c00608172444600308172080a00508171b30e00718171760a0052817169c20010017144c6003181712c4400218171074600318170d5c800428170bcc400228170b082001081709784002181707206003281704008004381701a460032816f8f1600ba816f82420011816f1c100089816f0f020011816e9ad2009b816e73c60034816e4c860034816dfe0c0069816dbc0a0058816daec20011816d94440024816d87020011816d6c840024816d44860035816ce6ce007d816c7a900090816c44480049816bf24c006d816bad8a005c816b5a4c006f816b4c820012816b30c40025816b06c60038816a885200a9816a5e060038816a33460039816a088600398169cf88004c8169878a00608169790200138169224c00748168d94a00618168cac200148168ad4400278167fc1800ec8167ed4200148167cf4400288167a286003c81670b9400c98166bf8a006581669186003e81668242001481665446003e816635440029816625c200148165f786003e8165d844002a81656b0e009181654b84002a81650c8800548164ecc4002b8164ad48005481647d46004081645d44002b81642d0600408163cc4c008281638b080056816328cc00838162c5cc0084816294060043816272c4002c81626202001681624084002d81622fc200168161db8a0071816175cc0087816142c6004481613182001781610f44002e8160ca88005c816096860045816073c4002e81606282001781603f84002f815fc4ce00a4815f6c4a0076815ecb9200d6815e83480060815e4d060049815e16460049815cdc2201a3815ca3c6004b815c91020019815c1f8c0097815bf9840033815be6420019815bc0040033815b8686004d815b7342001a815b3946004d815b12840034815aff02001a815a4ed200eb8159ebca0084815973cc00a081593786005081592342001b8158e68600518158a94600528158808400368158050c00a58157b208006e8157734600548157348600548156caca008d815675c8007181560a8a008f8155f4c2001d8155055601408154c30600588154808600588154274800788153e3c600598153a006005b815372c4003c81535c02001f81532e44003c81525f12011581521906005d81520182001f81518c0a009d8151744200208150fd4a009e8150b586006081509d4200208150244a00a281500c020020814fc2860062814f91840041814efd0c0096,0,⟨121131705627667,121131705627820,-152,-45279276,-45279122,154⟩⟩
  | 1 => ⟨0,12899,20076,2179,160,0x8189eac2000a8189be4c003b8189af84001401899946001e818982c6001e81897b82000a81896506001d81895604001481893f86001e81892906001e81891286001e81890b02000a8188a11c008e8188738c003c81886bc2000b81885c84001481885502000a01881012005c8188008400158187e1c800298187d24400148187b388002a81879c46001e81876d8c003f81875e0400148187468600208187178c003e81870fc2000b8187000400150186c90e00490186a18a003581869982000a0186720a003581865a06002081865202000b81862a4a00358185da14006b8185c20600208185b1c400158185814c004181856906002001854888002c81853844001581851788002c8185074400168184cdce004c8184bd44001681849c88002c8184730a003781846ac2000b8183f65c009c8183ee02000b8183d4c600218183bbc600228183aac4001681836fce004f81833d0c00448183128a00388182f088002e8182d6c600228182bd0600228182920a003a01827846002281826fc2000c01823bcc0045818221c600228182104400188181f64600228181d348002f8181b90600238181a784001781816a0e005281812350005f81811a82000b818108c400188180ee0600248180e542000b8180afcc004801809dc40018818082c60024818043ce0054818031c4001881800d880030817fe04a003c817fd702000d817fa98a003c817f8e060025817f8502000c817f72840019817f4dc80031817f32460025817f1fc40018817f1682000c817f04040019817ee8460025817ecc460025817ea7080032817e94440019817e8b02000c817e5c4a003f817e1a4e0058017deb0a003f817de182000c817dce84001a817da8880032817d5c500066817d5282000d817d190c004d817cae96008e817c91460027817c8782000d817c6a460027817c56c4001a017c4d02000d817c2f860027817bfe8a0041817ba5920077017b69cc0050817b23ce005d817b0fc4001b817af1860028817ac9480036817a8c8c0051817a6e060029817a5984001b817a120e005f8179f34600298179d44600298179964c005381797746002981796284001c81794346002a817938c2000e81792404001b81790486002a8178bb0e006281789b46002b81788644001c81786686002a81785bc2000e81783bc6002b8177c656009d8177bb82000e81777acc005681776504001d81774486002c81772406002b01771902000f8176f846002b8176e284001e8176d782000e81767f90007581765348003b81763d04001e81763202000f8175d8d000778175ac08003b81758a46002d817573c4001e8174ebd800b6,0,⟨91320594164933,91320594165246,-310,-102841888,-102841574,314⟩⟩
  | 2 => ⟨0,20076,24971,3361,160,0x81983ec4000e81982e4600178198078e00338197ebca00258197e64200078197b45200438197a386001601979884000f819792c20008819787c4000e8197770600170197554c002d81974486001681973ec2000881971d0c002d0197010a00258196fb4200088196ea4600168196b752004481969aca0026819689c6001781967308001e019661c6001781965644001081965082000701963f86001781963404000f0195fa94004d8195dd8a00278195c688001f8195b50600178195980a00268195924200088195750a002781956f42000881955dc600178195408a002781953a82000881951d4a00278195178200088194fa0a00278194f40200088194e28600178194c50a00280194a14c002f01949b82000801948f84001081947dc6001881944812004781944242000881943644001081940c4e00388193fa4600188193ee4400108193e84200088193b81000408193938c003181938186001881937b42000801936f440010819357080021819344860018819313d000418193014600198192fb4200088192b796005a8192a506001981929ec2000881928c460019819279c6001981926d440010819267020009819241cc00318191fd16005c0191d14e003a8191be46001a8191b1c4001081918bcc003381918582000881917286001a81916604001181915f82000881914c86001981913fc4001101912cc6001a8191068c00338190ecc800228190e00400110190c68800228190b346001a8190930a002b81908c82000881907f8400128190524e003c01903ec6001a819031c4001181902b420009818ff0d2004e818fdd06001a818fd0040012818fa20e003d818f814a002c818f7a820009018f6d840011818f66c20009818f1e160061818f0a06001b818ef606001a818edb480024018ec746001b818eb9c40012818e9f080023818e91840012818e7d86001b818e4e4e003f818e40c40012818e3a020009818e114c0036818ddad00049818dc686001b818db206001c818d96880024818d8206001c818d74440012818d5f86001b018d44080025818d2f46001c818d0c8a002e818d05c20009818ce30a002e018cdc02000a818cb94a002e818cb242000a018c9d46001b818c8f440013818c7a46001c818c7342000a818c5e06001c818c50040012818c4902000a818c25ca002f818c1086001c818be60c0039818bc9880026818b7b160068818b73c2000a818b65840013818b5e42000a818b50040013818b33480026818af990004d018af242000a818ab1120057818a9b06001d018a768a0031818a6086001d818a5942000a818a1e90004e818a1702000a8189f24a0031,0,⟨77384721854684,77384721855157,-444,-155507824,-155507350,474⟩⟩
  | 3 => ⟨0,24971,28739,4517,160,0x81a34f02000681a3394a001d81a334c2000681a32c04000c81a32782000681a31ec4000b81a31186001281a30d42000601a30006001181a2e9ca001e01a2cb0e002981a2a312003581a28cca001e81a27b08001881a27204000c81a26486001201a26042000681a25744000b81a21d1a004e81a21404000c81a20686001281a20202000681a1e70c002481a1de04000c81a1d982000681a1b0d2003681a1a7c4000d81a1a302000681a19586001201a17eca001e01a17a42000681a1638a001e81a155c6001381a15142000681a14804000c81a13a46001201a135c2000681a11f0a001f81a11a42000681a11144000c81a10346001381a0f108001881a0e346001381a0d546001281a0c786001201a086dc005781a08202000681a078c4000c81a0584e002c81a0410a001f01a024cc002581a02042000681a01246001381a004060013019ffac4000c819fde8c0026819fd9c20006819fcbc60013819faf8c0026019f97ca001f819f768e002d819f6d04000c819f68420007819f5ec4000c819f34120039819f174c0027819f04480019019ef5c60013819eec44000d819ed908001a819ecf84000c819eadce002d819e9f460014019e6558004d819e5b84000d819e4d060013819e3e860014819e2fc60013819e2b020007819e0dcc0027819dff060013819df544000d019dd30e002e819dc904000d819db588001a819d980c0028019d7f4a0021819d70860013819d6b820007819d52ca0021819d4dc20007819d3ec60014819d3504000d819d26060014819d17060014819cf44e002e819cea44000d819ce5420007819ccc4a0022819cbd060014819ca908001a819c9a060014819c8fc4000e819c8ac20007819c6c8c0028819c534a0022819c44060014019c35060014019c25c60014819c20820007819c020c0029819bf2c60014819bd94a0022019bd4420007019ba612003e819b8c4a0022019b6d8c0029819b68420007819b5e04000e819b3f0c0029819b39c20007819b2a460015819b2004000e819b1ac20006819b1044000e819ad1d80054019accc20007819abd060014019ab284000e819a8dce0031819a8344000e819a73860015819a6e420007019a63c4000e819a3ece0032819a1f0c002a019a1484000e8199ff48001c8199ef4600168199d4ca00230199cf8200078199c4c4000e8199b4c600168199af82000781999f860015819994c4000e81998f42000881996490003981993412004101992e820007819923c4000e8199138600168198fdc8001d8198d290003a8198c20600158198a14c002c81989c02000781985a58005881984f44000e819849c20008,0,⟨68847639728318,68847639728951,-562,-203987605,-203986971,634⟩⟩
  | 4 => ⟨0,28739,31811,5671,160,0x81ac4c44000a81ac27d4003081ac158a001981ac1202000481abff8a001981abfc02000501abe60c001d81abde84000a81abdb02000501abc88a001881abaece002381aba784000a01aba3c2000481ab8d8c001e81ab7b0a001981ab7006000e81ab6c42000581ab59ca001981ab5602000581ab438a001981ab3846000f01ab2d06000f81ab21c6000f81ab1e42000581ab1306000e01ab0b84000a81aaf50c001e81aad352002d81aabccc001e81aaadc8001481aa8bd2002e81aa8444000a81aa7906000f81aa7542000581aa69c6000f01aa5e86000f81aa56c4000a81aa5302000581aa4b84000a01aa30ce002481aa2944000a01aa2582000581aa1a06000f01a9ec58003d01a9e484000b81a9e0c2000581a9cd8a001981a9be48001581a9b684000a81a99412002e81a99042000501a97cca001a01a96d88001481a965c4000b81a95a06000f01a93f0e002481a92b8a001a81a91c08001581a9088a001a81a8fd06001081a8f146000f81a8e586001081a8e182000581a8d5c6001081a8c24a001a81a8b686000f81a8a6c8001581a89b06001001a89344000a81a88f42000601a88784000a81a88382000581a86fca001b81a86bc2000581a8544c001f01a84c44000b81a84086001081a83486001081a83082000581a824c6001081a818c6001081a8050a001a81a7e112003081a7d108001581a7c904000b81a7bd06001081a7ad08001581a7a504000b81a7a102000581a77118004181a75cca001a01a758c2000601a750c4000b81a74486001081a73488001581a7204a001b81a71c02000681a707ca001b81a6f788001581a6df4c002181a6caca001b81a6c6c2000581a6b24a001c01a6ae42000581a6a604000b81a699c6001001a68988001681a67d06001181a670c6001081a66884000b81a65c46001081a64bc8001681a62692003281a61e44000b01a5f912003281a5f502000581a5e886001101a5e044000b01a5cf88001601a5c306001101a5bac4000b81a5ae46001081a5910e002781a577cc002281a56f84000b81a54594003881a538c6001101a53044000b01a52c42000681a5170a001c81a512c2000681a4fdca001c81a4f982000581a4ecc6001181a4e444000c81a4d786001181a4d342000581a4c686001181a4be04000c81a4a48c002281a497c6001181a48688001781a479c6001181a46d06001181a4578a001c81a44648001781a43dc4000c01a43982000501a4240a001d81a3fd12003481a3f046001181a3ebc2000681a3e344000c81a3b7d4003981a3aac6001281a3950a001d81a38388001781a37ac4000c81a36dc6001101a3538c0023,0,⟨62750405440709,62750405441502,-672,-250629562,-250628768,794⟩⟩
  | 5 => ⟨0,31811,34103,6827,142,0x81b2f88c001881b2ef06000d81b2e586000c01b2dc06000d81b2bf52002681b2b904000901b2af46000d81b28918003381b285c2000481b27f44000901b275c6000c81b26c06000d01b26902000501b258ca001581b255c2000481b24f44000981b24586000d81b22f0e001e81b22884000801b22542000581b21bc6000d81b21544000881b20b86000d81b1fe88001181b1f804000901b1eb08001181b1d78c001a81b1cdc6000d81b1c744000981b1aa12002781b1934e001e81b18cc4000901b18306000d81b17906000d81b175c2000581b16c06000d81b16246000d81b15b84000901b15842000481b1480a001681b14482000481b1344a001681b13102000581b12706000d81b12084000981b11348001181b10946000d01b102c4000981b0ff82000581b0ef0a001681b0e1c8001101b0d7c6000d81b0d104000981b0cdc2000581b0c3c6000d81b0bd44000981b09f52002881b09c02000481b09206000e01b07dcc001a81b073c6000e81b05910002381b04f06000e81b030d2002801b026c6000d01b01948001201b00f46000e81b00884000901b00502000481afea10002481afe6c2000581afcb90002481afc842000481afb74a001701afa9c8001281afa304000981af9f82000501af98c4000981af8e86000d81af76ce002001af5116003281af4348001381af3906000d81af3244000981af2806000e81af1a48001281af090a001781aefec6000e81aefb42000581aef444000981aedc4e002081aed1c6000e01aec786000e81aec084000901aeb646000e01aeb2c2000481aea14a001881ae9388001281ae6d56003381ae69c2000581ae5f46000e81ae4a4c001c81ae3fc6000e01ae3546000e81ae15d2002a81ae044a001781adef0c001c81add68e002181adcf84000a01adc148001281adba44000a81adac08001381ada186000e01ad9a44000901ad8fc6000e81ad8c42000581ad8504000a81ad7a86000e81ad6c48001381ad6186000e81ad56c6000e81ad4fc4000a81ad4506000e81ad4182000581ad2f8a001881ad2c02000401ad24c4000a81acf65a003e81aceb86000e81ace444000a01acd986000e81acd602000501accb06000f81acb90a001881aca38c001d81ac9fc2000481ac9506000f81ac8a06000e81ac6d10002781ac5e88001381ac5744000a81ac53820005,0,⟨58224795702107,58224795703060,-772,-294034531,-294033577,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 34102 16560 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0xa7590053935029c02814db4c0a6c0c0533310298fb814c2f00a5fd0052e3e029612014a9c80a532e0525440292318148fc80a4620051ff1028f850147a580a3b5c051a78028c120145eb00a2d760516420289f08144d9c0a2100050e0d02854881426400a0f1005068202827b8140b8c0a03ae050042027f54813f21009f39804f798027a67013ca3009e1aa04efaf027618813ae6c09d3a804e80a02736b01398ec09c65c04df74026f69813764009b74e04d9ba026c8a0135c8009aa4e04d1d10267e50133c6c099a1a04caf90263ba8131544097d8004be01025cbe012dcb8096b4404b27f025874012b6c809518a04a71a0253218129248094248049e88024e6281268680932680494a50249dc8123c240916680489410242a70120928090080047d28023d01011d6ec08e4ec04703f023791011a5d408cbf2045d96022d8f811678008aeba044e4e0223c881118c40886d2043f29021edc810e5600869bc0430480214320109b180843ae041e7b020e638106550081d3004033b0200a280ff52807f68803f0d501f75680fa03c07c26a03dc8101ea9d00f36a807962803bd9801dd6400ec85c07582603956801c73500e2b480706da037f9f01b38980d6620069fe403409e019d9c80cbfe4063b8803174c01813e00bacac05b3d0000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 34103 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 34103 0 0 [(b0,0),(b1,12899),(b2,20076),(b3,24971),(b4,28739),(b5,31811)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 34103 (word i)
noncomputable def thWf (i : Nat) := high 34103 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 27889100406221704650 s3 16560 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 34102 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 34103 * sg i else 34102+1-34103) (sA i) (sB i) (sp i)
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
end PrimeAP.Th97

noncomputable section
namespace PrimeAP.ThrQ97
open CutSound.PagesQ9 PrimeAP.Th97

def P : Plan := ⟨16560,457569,34102,34103,1⟩
def seed128 : Nat := 340302915993483983031891952679196887405
theorem unit128 : EdgeG.Covers 128 16560 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7840000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999957145860) (vN := 7840139768744) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 495767 10040226331809 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 16560 495767 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 97 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 97 P 333 tlWf thWf :=
  ThrGen.o2_gen 97 P c 333 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ97
end
end

section
/-! Final interval checks for the cyclic group modulo 97. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 97 at mesh 16560. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue97

theorem cover : Edge.Covers 49680 1 (Edge.unit Pilot.Q97.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 97 (Cyclic.tab 97) SegCert.pm (SegCert.ck 97) Pilot.Q97.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 16560 1399986 1000000000 62285 280893 172071 1 0 186856 1029532 :=
  SegCert.window 1000003085 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 97).nc).map
    (fun x => S1DigQ.rowI 97 ((Cyclic.tab 97).res.getD x 0))).Perm Pilot.Q97.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 97 Pilot.Q97.seed 1000000001 62285 27 186856 1029532 280893 20
    Pilot.Q97.us Pilot.Q97.cfg Pilot.S97.s97 (Pilot.WordsP.hsOf Pilot.Q97.rs) (Pilot.Q97.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q97.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 97 49680 1000000001 62285 186856 1029532 280893 20
    Pilot.Q97.cfg Pilot.S97.s97 (Pilot.WordsP.hsOf Pilot.Q97.rs) Pilot.S97.l97 :=
  (SegCert.contexts (lw := 2736) (Pilot.Q97.rs.map Prod.snd) cover Pilot.S97.ok97 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q97.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 97 49680 1000000001 27 Pilot.Q97.cfg Pilot.Q97.us Pilot.S97.s97 :=
  (SegCert.contexts (lw := 2736) (Pilot.Q97.rs.map Prod.snd) cover Pilot.S97.ok97 check rfl).2

end PrimeAP.Glue97
end

namespace PrimeAP.SplitB97
open Pilot.Nd97

theorem hG97 : Pilot.ChainH.cstU 48 30 367104 304820 242536 180253 117968 55685 (fun cu =>
    Pilot.CheckP.bodyGT 48 30 25 81 30 367103 304818 242533 180249 117963 55679 cu
      (Pilot.Q97.wr 1) (Pilot.Q97.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q97.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB97

namespace PrimeAP.SplitRec97
open Pilot.Nd97

theorem plan : SplitRec.Plan Pilot.Check95.p97 pP 48 34108 2880 2592 30 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 2880 48 30 34108 pP.cs
    (SplitRecC2.obGs 48 30 25 304820 81 30 367103 304818 242533 180249 117963 55679 367104 242536 180253 117968 55685 (Pilot.Q97.wr 1) (Pilot.Q97.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 98243328 xGL4.val) (Pilot.CheckP.fldAt 0 98243328 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 2592 48 27 34108 pP.cs
    (SplitRecC2.obRt 1 48 27 367104 304820 242536 180253 117968 55685 false true true (Pilot.Q97.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88420224 xR1L4.val) (Pilot.CheckP.fldAt 0 88420224 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec97 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 97 Pilot.Check95.p97 (Cyclic.tab 97) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p97 (Pilot.Check95.p97.outs Pilot.Q97.o97) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 97).J,
        NdG.RecP Pilot.Check95.p97 Pilot.Q97.o97 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q97.wr 1).A) (B := (Pilot.Q97.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec97

noncomputable section
open CutSound

namespace PrimeAP.Inst97G

def D97 : CutSound.PDesc.PDesc :=
  ⟨16560, 1399986, 62285, 280893, 172071, 1, 0, 186856, 1029532, 48, 30, 9, 27, 9, 27, 81, 25, 2736,
   367104, 304820, 242536, 180253, 117968, 55685, 367103, 304818, 242533, 180249, 117963, 55679, 2592, 2880⟩

abbrev Box97 := WordPair.Box D97 Pilot.Q97.o97

theorem layout97 : WordPair.Layout 97 D97 Pilot.Check95.p97 Pilot.Q97.o97
    true true true true true false Pilot.Fw97.f0.val Pilot.Fw97.f1.val Pilot.Fw97.fT.val where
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

theorem inputs97 : WordPair.Inputs D97 Pilot.Q97.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q97.rs) Pilot.S97.l97 1440
    Pilot.Fw97.f0.val Pilot.Fw97.f1.val Pilot.Fw97.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw97.f0.property
  hF1 := Pilot.Fw97.f1.property
  hFT := Pilot.Fw97.fT.property

theorem lowCert97_of (hn : PrimeAP.BridgeP.NodeSoundP 7840000000000 Pilot.Check95.p97 Pilot.Q97.o97 333)
    (B : Box97) : PrimeAP.LowCert 7840000000000 97 :=
  WordPair.lowCert layout97 inputs97 Glue97.WC Glue97.TC Glue97.FC Glue97.T Glue97.perm
    rfl rfl (LongCert.mono LongQ97.longCert (by decide)) hn B

end PrimeAP.Inst97G

end

/-! Packed node certificates for modulus 97, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst97N
open NodeCert Pilot.Nd97 Pilot.Q97 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 97, XsP, R1P, ThrQ97.P, Th97.tlWf, Th97.thWf, pairs 48⟩
def u0 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 0) = true} := ⟨(), by decide +kernel⟩
def u1 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 1) = true} := ⟨(), by decide +kernel⟩
def u2 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 2) = true} := ⟨(), by decide +kernel⟩
def u3 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 3) = true} := ⟨(), by decide +kernel⟩
def u4 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 4) = true} := ⟨(), by decide +kernel⟩
def u5 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 5) = true} := ⟨(), by decide +kernel⟩
def u6 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 6) = true} := ⟨(), by decide +kernel⟩
def u7 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 7) = true} := ⟨(), by decide +kernel⟩
def u8 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 8) = true} := ⟨(), by decide +kernel⟩
def u9 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 9) = true} := ⟨(), by decide +kernel⟩
def u10 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 10) = true} := ⟨(), by decide +kernel⟩
def u11 : {_u : Unit // NodePack.verify data 12 (NodePack.atJob data 12 11) = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem ran : NodePack.Run data 12 0 (jobs (NodePack.metaRows data 12)).length := by
  have hr := (NodePack.join (NodePack.join (NodePack.join (NodePack.one u0.property) (NodePack.join (NodePack.one u1.property) (NodePack.one u2.property)))
    (NodePack.join (NodePack.one u3.property) (NodePack.join (NodePack.one u4.property) (NodePack.one u5.property))))
    (NodePack.join (NodePack.join (NodePack.one u6.property) (NodePack.join (NodePack.one u7.property) (NodePack.one u8.property)))
    (NodePack.join (NodePack.one u9.property) (NodePack.join (NodePack.one u10.property) (NodePack.one u11.property)))))
  rw [show (jobs (NodePack.metaRows data 12)).length = 12 by decide +kernel]
  exact hr

set_option maxHeartbeats 4000000 in
theorem C97 : NdG.NdCtx 97 p97 (Cyclic.tab 97) pP ThrQ97.P 16 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p97 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 12) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p97.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p97.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o97.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p97.hs)
    [NdRec1G.RB p97 o97 (Cyclic.tab 97) 0, NdRec1G.RB p97 o97 (Cyclic.tab 97) 1] :=
  NdRec1G.box_of (p := p97) (o := o97) (t := Cyclic.tab 97) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o97).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o97).trans (wa 2))

theorem nodeSound97_r {Kc KA : ℕ}
    (C : NdG.NdCtx 97 p97 (Cyclic.tab 97) pP ThrQ97.P Kc KA)
    (hrec : Recs data p97 o97) :
    BridgeP.NodeSoundP 7840000000000 p97 o97 333 :=
  NodePack.sound data 12 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ97.o1 ThrQ97.o2

end PrimeAP.Inst97N
end

namespace PrimeAP
theorem low97 : LowCert 7840000000000 97 :=
  Inst97G.lowCert97_of (Inst97N.nodeSound97_r Inst97N.C97
    (SplitRec97.hrec97 Inst97N.C97)) ⟨SplitB97.hG97, SplitB97.pos2⟩
end PrimeAP
end

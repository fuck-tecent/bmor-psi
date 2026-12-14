import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N103
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 103. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th103
open Pilot Threshold

def c : Thr.Cst := ⟨15589,430739,79233244989325253987440642543,8820800091574835693537753825280,44144787456000,281474976710656000000000,325,1000000000,102⟩
def s3 : Nat := 1461532888368232528442181518672339255246879063607
def jb : Nat := 969164
def row : Nat → Block
  | 0 => ⟨0,0,12143,997,160,0x815ead120081815e8188003a815e4b4a0048815e4042000f815e2a44001d815e0986002c815dfe82000f815da6500075815d9b42000f815d588c0059815d20ca004a815d1582000f815cff44001e815cf402000f815cb04c005a815c8e46002e815c558a004b815c058e006b815bcc0a004d815bc082000f015b9dc6002e815b86c4001f815b63c6002f815b3548003e815b1e04001f815b1242000f815afac40020815ad786002f815aa848003f815a84c6002f815a01d600af8159f5c2001081599550008081598942001081591bd200928158f70600318158d24600318158884c006381584a0a005381583d820011815824c400218158184200108157ff4400228157d98600328157814e007681571b9000878156e848004581569b0c006781565a4a005681560c4c00688155ff4200128155e50400228155bd86003581554692009f81551e8600358154f68600358154ce460036815498880048815454ca005a8154474200128153f54c006d8153b0ca005c8153a30200128153874400258152e09800de8152d28200138152b644002681528c0600388151fe1400bd8151b68a006081518b46003981517cc20014815151860039815134440027815125c200148150fa06003a8150dcc400278150760e008981505844002881501d08004f814fff040028814fc348004f814f9646003c814f78040029814f4ac6003c814eef8c007a814eb2480051814e55cc007c814df88c007c814dc986003f814daa440029814d9a820015814d7b04002a814d6b420015814d1c0a006a814cbc4c0080814c8c060040814c7c020015814c5bc4002b814c1ac80057814bea060041814bc944002c814bb9020015814b9804002c814b248e009a814ad14a006f814a39d200ca8149f608005b8149c2c6004481498f460045814867a2018a814832860047814820c200178147b60c008f81479204003081478002001881475c040030814726060048814713c200188146dd4600498146b8c400308146a68200198146009200dd8145a34a007c8145324c00978144f986004c8144e68200198144ad46004c814473c6004d81444d4400338143d90c009b81438b08006981435006004e814314c6004f8142b14a008581426108006b8141fc4a00868141e7c2001b81410656012d8140c8060053814089460054814035480070813ff5c60054813fb6060055813f8b440039813f7602001d813f4b040039813e87d20104813e46060058813e3002001d813dc14a0094813dab02001e813d3b0a0095813cf746005a813ce082001f813c6e8a0098813c57c2001e813c12c6005c813be484003e813b588c008d,0,⟨120962668508233,120962668508386,-152,-42621502,-42621348,154⟩⟩
  | 1 => ⟨0,12143,18899,2179,160,0x8172d1c200098172a80c003881729a04001301728506001c81727006001c817269020009817253c6001c817245c40013817230c6001c81721b86001c81720646001d8171ff02000981719b9c00858171708c003981716942000a81715b040013817153c2000a017112d200568171044400148170e74800268170d8c400148170bbc800268170a5c6001e81707a0c003a81706b44001481705546001d8170290c003b817021c2000a817013040013016fdf0e0046016fb9ca0031816fb282000a016f8d0a0032816f76c6001e816f6f42000a816f498a0032816efe540064816ee786001f816ed8440014816eaa8c003d816e93c6001e016e75080029816e65c40015816e47080029816e37c40014816e018e0048816df2440015816dd3080029816dac4a0034816da482000a816d36dc0093816d2f02000a816d17460020816cff86001f816cefc40015816cb84e004a816c884c0040816c604a0036816c4048002a816c28060021816c0fc60020816be78a0036016bcf060020816bc702000b016b964c0041816b7dc60021816b6d440016816b54c60020816b33c8002c816b1b460021816b0ac40016816ad0ce004d816a8e500059816a85c2000b816a75440016816a5c060022816a53c2000b816a214c0043016a108400178169f70600228169bbce004f8169aac40016816988c8002e81695e0a003981695582000b81692a8a0039816910c6002381690802000b8168f6c400178168d448002e8168ba0600238168a8c400178168a002000c81688ec4001781687486002381685a46002381683748002f81682584001781681cc2000c8167f0ca003b8167b2ce00520167864a003c81677d42000c81676b840017816747c800308166ffd000608166f6c2000c8166c08c004881665c560086816640c6002581663782000c81661c060025816609c4001801660082000c8165e4c600258165b68a003e816562d2007001652a8c004b8164e88e00588164d5c400198164b946002681649348003281645a4c004c81643d86002781642a4400198163e70e005a8163ca0600278163acc600278163728c004d816355460027816341c4001a81632446002881631a82000d816306c4001a8162e94600278162a40e005d81628646002781627244001b81625446002881624a82000d81622c4600288161bd9600948161b382000d8161768c005281616244001b816143860029816124c6002901611a82000d8160fbc600298160e744001c8160dcc2000e81608a10006e81606088003781604b84001c81604102000e815fed500070815fc3080038815fa346002b815f8e04001c815f0e1800ab,0,⟨91151557045499,91151557045812,-310,-96808924,-96808610,314⟩⟩
  | 2 => ⟨0,18899,23507,3361,160,0x81804ec4000d81803f06001581801ace0031818000ca0022817ffb820007817fcc92003f817fbcc60015017fb244000e817fad020007817fa284000e817f92860015817f63520040817f5dc20007817f3e0c002a017f238a0023817f1e420007817f0e460016817ede520040817ec38a0023817eb3460016817e9dc8001d017e8dc60015817e8304000e817e7d820008017e6d460015817e6284000f017e2c940048817e114a0024817dfb88001d817deb060016817dcfca0024817dca420008817daeca0024817da9420008817d99060015817d7d4a0025817d77c20008817d5c4a0024817d56c20008817d3b0a0025817d35820007817d24c60016817d090a0025017ce78c002d017ce2020007017cd6c4000f817cc6060017017cb5460016817c938c002d817c8e020007817c82c4000f817c5b4e0035817c4a460017817c3f04000f817c39420007817c0bd0003d817be9cc002d817bd8860017817bd2c20008017bc784000f817bb088001f817b9f460017817b7150003d817b60060017817b5a420008817b1a960055817b09060017817b03420008817af1c60017817ae0460017817ad4840010817acec20008817aabcc002e817a6b160057017a41ce0037817a30060018817a2404000f817a008c00308179fa8200088179e88600188179dcc4000f8179d6c200088179c4c600188179b8c400100179a6c60018817982cc003081796ac8002081795ec400100179468800218179344600188179160a0028817910020008817903c400118178d94e00380178c70600198178bac400108178b482000881787d52004a81786b06001881785e8400118178334e003a8178144a002981780e420008017801c400118177fb8200088177b716005b8177a446001981779146001a817778480021017765460019817758c4001181773f880022817732c4001181771fc600198176f38e003b8176e6c400118176e04200098176ba0c0033817686d0004481767386001a81766046001981764688002381763306001a817626440011817612c6001a0175f8c800228175e546001a8175c4ca002c8175be02000981759d8a002b017596c200098175760a002c81756f82000801755bc6001b81754e84001181753ac6001b81753442000881752046001b81751304001281750c8200088174eb4a002d8174d746001a8174af4c003681749488002381744a960063817443c2000981743644001281742f8200098174220400128174070800248173d0d000490173c9c2000981738c520052817377c6001b0173558a002e817340c6001b817339c2000a8173029000498172fb82000a8172d8ca002e,0,⟨77215684735250,77215684735723,-444,-146386797,-146386323,474⟩⟩
  | 3 => ⟨0,23507,27054,4517,160,0x818ab9020005818aa44a001c818aa0420005818a9804000b818a93c20006818a8b84000b818a7f060011818a7b020005018a6e860011818a59ca001b018a3c8e0027818a17120032818a020a001c8189f14800178189e904000b8189dc4600110189d80200058189cfc4000b818998da004a81899044000b818983c6001181897f8200058189660c002281895d84000c81895942000581893312003381892a84000c8189260200068189194600110189040a001c8188ea4c00228188dd4600128188d90200058188d084000c8188c38600110188bf4200068188a9ca001c8188a542000681889cc4000c81888fc6001181887e88001781887186001181886486001281885746001101881a5c005281881602000581880d44000c8187ee8e00298187d8ca001d0187be4c00238187b9c200068187acc6001281879f86001101879684000c81877c0c002481877782000681876a46001181874fcc00240187398a001d81871a4e002a81871144000c81870cc2000681870404000c8186db9200368186c08c00248186ae8800180186a106001281869804000c81868608001881867d04000c81865d4e002a81864f86001201864206001201861912003781860fc4000c8186020600138185f44600128185e68600128185e20200068185c68c00258185b8c600128185af84000d01858f4e002b81858604000c8185738800198185578c00250185408a001f81853286001281852dc200078185168a001f818511c20006818503c600138184fa84000c8184ec8600138184de4600138184bd8e002b8184b404000d8184af420006818497ca0020818489860013818476c8001981846886001381845f04000c81845a42000781843dcc00268184260a001f818417c600130184098600130183fb0600148183f64200068183d98c00268183cb4600138183b34a00200183ae42000781836adc005a01834dcc0027818348c2000681833f04000d8183220c002781831d02000781830e860013818304c4000d8182ffc200078182f604000d8182bb58004e0182b64200078182a786001301829dc4000d81827b4e002e81827144000e81826286001381825d82000701825384000d818230ce002f8182130c002701820904000e8181f508001a8181e60600148181cd0a00220181c80200068181be04000e8181aec600148181a9c2000781819ac6001481819084000d81818b82000781816350003681813592003d01813082000681812644000e81811706001481810288001c8180d9d000368180ca4600150180c54200068180ab8a00238180a682000681806898005381805e44000e818059020007,0,⟨68682533704684,68682533705317,-562,-192026764,-192026130,634⟩⟩
  | 4 => ⟨0,27054,29937,5671,160,0x81930d14002e8192fbca00178192f84200048192e70a00178192e3c200050192cf0c001b8192c804000a8192c48200040192b34a001781929b0e002181929404000901929082000581927bcc001b81926a4a001881925fc6000e81925c42000481924aca00188192478200048192360a001781922b86000f019220c6000e81921646000e819212c2000481920846000e01920144000a8191ec4c001c8191cc92002a8191b74c001c8191a908001381918912002b81918204000981917746000f819173c2000481916906000f01915e46000e819157440009819153c2000581914c84000a0191338e002181912c44000a019128c2000481911e06000f0190f69600340190f2c200050190ebc4000a8190e80200058190d60a00188190c78800138190c044000a81909fd2002b81909c42000501908a0a001801907b88001381907444000a81906946000f01904fce002281903d8a001881902f08001381901c8a001981901186000f81900686000e818ffb86000f818ff7c20005818fecc6000f818fda8a0018818fcf46000f818fc0880014818fb586000e018fae04000a818faa820005018fa304000a818f9f420005818f8cca0019818f89020005818f72cc001d818f600a0019818f5506000f818f51420005818f4606000f818f3ac6000f818f280a0019818f0652002d818ef7480014818eefc4000a818ee486000f818ed5880014818ece04000a818eca420005818e9cd8003d818e89ca0019018e86020005018e7e84000a818e7306000f818e63c80015818e50ca0019818e4d020005818e39ca001a818e2a880014818e138c001f818e008a0019818dfc820005818de94a001a818dddc6000f818dd2460010018dc2c80014818db7460010818dabc6000f818da404000a818d98460010818d88c80015818d65d2002e818d5e04000b018d3b12002e818d37020006818d2b46000f018d2384000b018d13c80015018d0806000f018d0044000b818cf486000f818cd90e0025818cc14c0020818cb984000a018cad860010818c91ce0025818c86060010018c7e04000a018c7a020006818c664a001a818c62420005818c4e4a001b818c4a420005818c3e860010818c3684000b818c2a860010818c26820005818c1a860010818c1284000b818bfa4c0020818bee460010818bde480015818bd2460010818bc6060011818bb20a001a818ba1c80016818b99c4000b018b95820005018b814a001b818b5cd20031818b50860010818b4c820006818b4444000b018b27ce0026818b1b860010818b0f460010818afaca001c818aea480016818ae244000a818ad5c60011018abd0c0021,0,⟨62592085331143,62592085331936,-672,-235939481,-235938687,794⟩⟩
  | 5 => ⟨0,29937,32104,6823,143,0x8199774c001781996e46000c81996586000c01995c86000c81994192002481993b84000801993286000c81990e58003081990b4200048199054400080198fc46000c8198f346000c0198f04200040198e10a00148198de0200048198d80400088198cec6000d8198b98e001c8198b38400080198b08200048198a786000c8198a144000881989846000c81988c08001181988604000801987cc6000c019879c200048198674c001981985e46000c81985804000881983c9200258198270e001c819820c4000901981786000c81980e46000c81980b42000481980206000d8197f8c6000c8197f28400080197ef8200048197e00a00158197dd0200048197cd8a00158197ca8200048197c106000c8197bb0400088197ae8800118197a546000c81979bc6000d81978c4a001581977fc8001001977686000d81977044000881976d020004819763c6000d81975d84000881974152002681973e420004819734c6000c0197220c001981971886000d8196ff5000228196f5c6000c8196d95200260196cfc6000d0196c34800110196b9c6000c8196b34400090196b0420004819696d0002281969382000481967a1000228196770200048196670a0016819653cc001981965082000501964a44000881964086000d81962a0e001e019606d6002f8195f9c800118195f046000d8195e9c400098195e006000d8195d30800118195c30a00158195b946000d8195b60200058195af840008819598ce001f81958f06000d01958546000d81957ec4000801957506000d019571c200058195614a001681955448001181953056003081952d02000481952306000e81950f4c001a81950586000d0194fb86000d0194e15000238194de0200058194cd8a00168194b98c001a8194a24e001f81949bc4000901948e880012819487c4000981947a88001181947086000e019469c4000901945fc6000d81945c820004819455c4000981944bc6000e81943e48001281943446000d81942a46000d81942384000981941986000e8194160200048194054a0017819401c200040193fb0400098193cf5a003b8193c506000d8193be4400098193b0c800120193a686000e01939c86000d819395c400098193814c001c81937dc2000481937386000e81936986000d81934e10002581934088001281933984000981933642000581932f440009,0,⟨58156676078376,58156676079329,-770,-275981565,-275980611,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 32103 15589 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0x9d89004eacd0274d7013a23809cf9a04e5230271fe0138b4809c41604e07a026f40013739c09b83204d807026b998135b2409abe804d30402691581346f809a1c604cddd0265d60132cec0994b004c9e70263d48131cd80988f604c22d025f72812f7c809781204bb13025ccf812dea8096d5a04b5300259d8012c6a8095e3604ad09025534812a120094d5604a59602512681286fc094026049e64024ea101272c00933a204964f024adb812521c0925760490eb02482781239e00919380489790243c80121bb00909f8048307023fdc011f6d008ef0a0476d2023948011c19808dde0046bfd02353f0119ddc08c5aa04614302303c0117b8408b74e045931022bc4811541808a85a044fe30227828112a6c088dfe04452a0220b9010fa6c0879600439c6021b68010cb24085f6a042da00216498109cec0847e6041c0e020cde0106240082c66040dac0203aa01018200806d403ff6a01ff0780fe7c007eb7203f16801f4fd80fa1d407c7a003e0a601ef8600f6f3407a36403c6ff01e29380f05a0077f0203b5ae01d9d300eb5ac074df203a28b01cdd880e524c07244603857201c16600dea7806e9e8035f9d01ac8400d56980696360343b9019a0000c9cfc063c72030fcb01855c00c008005ddfa02e8e6016aa700afd6c055e38000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 32104 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 32104 0 0 [(b0,0),(b1,12143),(b2,18899),(b3,23507),(b4,27054),(b5,29937)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 32104 (word i)
noncomputable def thWf (i : Nat) := high 32104 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 29614199400420985350 s3 15589 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 32103 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 32104 * sg i else 32103+1-32104) (sA i) (sB i) (sp i)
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
end PrimeAP.Th103

noncomputable section
namespace PrimeAP.ThrQ103
open CutSound.PagesQ9 PrimeAP.Th103

def P : Plan := ⟨15589,430739,32103,32104,1⟩
def seed128 : Nat := 340304195985107834982951154463760843102
theorem unit128 : EdgeG.Covers 128 15589 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7840000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999936612683) (vN := 7840270391329) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 466938 10196277442060 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 15589 466938 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 103 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 103 P 325 tlWf thWf :=
  ThrGen.o2_gen 103 P c 325 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ103
end
end

section
/-! Final interval checks for the cyclic group modulo 103. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 103 at mesh 15589. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue103

theorem cover : Edge.Covers 46767 1 (Edge.unit Pilot.Q103.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 103 (Cyclic.tab 103) SegCert.pm (SegCert.ck 103) Pilot.Q103.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 15589 1400037 1000000000 58633 264422 161982 1 2 175900 969165 :=
  SegCert.window 1000000569 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 103).nc).map
    (fun x => S1DigQ.rowI 103 ((Cyclic.tab 103).res.getD x 0))).Perm Pilot.Q103.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 103 Pilot.Q103.seed 1000000001 58633 27 175900 969165 264422 20
    Pilot.Q103.us Pilot.Q103.cfg Pilot.S103.s103 (Pilot.WordsP.hsOf Pilot.Q103.rs) (Pilot.Q103.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q103.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 103 46767 1000000001 58633 175900 969165 264422 20
    Pilot.Q103.cfg Pilot.S103.s103 (Pilot.WordsP.hsOf Pilot.Q103.rs) Pilot.S103.l103 :=
  (SegCert.contexts (lw := 2907) (Pilot.Q103.rs.map Prod.snd) cover Pilot.S103.ok103 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q103.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 103 46767 1000000001 27 Pilot.Q103.cfg Pilot.Q103.us Pilot.S103.s103 :=
  (SegCert.contexts (lw := 2907) (Pilot.Q103.rs.map Prod.snd) cover Pilot.S103.ok103 check rfl).2

end PrimeAP.Glue103
end

namespace PrimeAP.SplitB103
open Pilot.Nd103

theorem hG103 : Pilot.ChainH.cstU 51 30 345579 286947 228315 169684 111051 52420 (fun cu =>
    Pilot.CheckP.bodyGT 51 30 25 81 30 345578 286945 228312 169680 111046 52414 cu
      (Pilot.Q103.wr 1) (Pilot.Q103.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q103.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB103

namespace PrimeAP.SplitRec103
open Pilot.Nd103

theorem plan : SplitRec.Plan Pilot.Check95.p103 pP 51 32109 3060 2754 30 27 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 3060 51 30 32109 pP.cs
    (SplitRecC2.obGs 51 30 25 286947 81 30 345578 286945 228312 169680 111046 52414 345579 228315 169684 111051 52420 (Pilot.Q103.wr 1) (Pilot.Q103.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 98266596 xGL4.val) (Pilot.CheckP.fldAt 0 98266596 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 2754 51 27 32109 pP.cs
    (SplitRecC2.obRt 1 51 27 345579 286947 228315 169684 111051 52420 false true true (Pilot.Q103.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88441242 xR1L4.val) (Pilot.CheckP.fldAt 0 88441242 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec103 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 103 Pilot.Check95.p103 (Cyclic.tab 103) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p103 (Pilot.Check95.p103.outs Pilot.Q103.o103) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 103).J,
        NdG.RecP Pilot.Check95.p103 Pilot.Q103.o103 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q103.wr 1).A) (B := (Pilot.Q103.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec103

noncomputable section
open CutSound

namespace PrimeAP.Inst103G

def D103 : CutSound.PDesc.PDesc :=
  ⟨15589, 1400037, 58633, 264422, 161982, 1, 2, 175900, 969165, 51, 30, 9, 27, 9, 27, 81, 25, 2907,
   345579, 286947, 228315, 169684, 111051, 52420, 345578, 286945, 228312, 169680, 111046, 52414, 2754, 3060⟩

abbrev Box103 := WordPair.Box D103 Pilot.Q103.o103

theorem layout103 : WordPair.Layout 103 D103 Pilot.Check95.p103 Pilot.Q103.o103
    true true true true true false Pilot.Fw103.f0.val Pilot.Fw103.f1.val Pilot.Fw103.fT.val where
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

theorem inputs103 : WordPair.Inputs D103 Pilot.Q103.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q103.rs) Pilot.S103.l103 1530
    Pilot.Fw103.f0.val Pilot.Fw103.f1.val Pilot.Fw103.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw103.f0.property
  hF1 := Pilot.Fw103.f1.property
  hFT := Pilot.Fw103.fT.property

theorem lowCert103_of (hn : PrimeAP.BridgeP.NodeSoundP 7840000000000 Pilot.Check95.p103 Pilot.Q103.o103 325)
    (B : Box103) : PrimeAP.LowCert 7840000000000 103 :=
  WordPair.lowCert layout103 inputs103 Glue103.WC Glue103.TC Glue103.FC Glue103.T Glue103.perm
    rfl rfl (LongCert.mono LongQ103.longCert (by decide)) hn B

end PrimeAP.Inst103G

end

/-! Packed node certificates for modulus 103, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst103N
open NodeCert Pilot.Nd103 Pilot.Q103 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 103, XsP, R1P, ThrQ103.P, Th103.tlWf, Th103.thWf, pairs 51⟩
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
theorem C103 : NdG.NdCtx 103 p103 (Cyclic.tab 103) pP ThrQ103.P 17 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p103 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 13) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p103.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p103.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o103.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p103.hs)
    [NdRec1G.RB p103 o103 (Cyclic.tab 103) 0, NdRec1G.RB p103 o103 (Cyclic.tab 103) 1] :=
  NdRec1G.box_of (p := p103) (o := o103) (t := Cyclic.tab 103) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o103).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o103).trans (wa 2))

theorem nodeSound103_r {Kc KA : ℕ}
    (C : NdG.NdCtx 103 p103 (Cyclic.tab 103) pP ThrQ103.P Kc KA)
    (hrec : Recs data p103 o103) :
    BridgeP.NodeSoundP 7840000000000 p103 o103 325 :=
  NodePack.sound data 13 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ103.o1 ThrQ103.o2

end PrimeAP.Inst103N
end

namespace PrimeAP
theorem low103 : LowCert 7840000000000 103 :=
  Inst103G.lowCert103_of (Inst103N.nodeSound103_r Inst103N.C103
    (SplitRec103.hrec103 Inst103N.C103)) ⟨SplitB103.hG103, SplitB103.pos2⟩
end PrimeAP
end

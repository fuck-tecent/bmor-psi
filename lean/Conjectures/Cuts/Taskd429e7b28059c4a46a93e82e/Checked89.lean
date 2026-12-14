import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N89
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 89. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th89
open Pilot Threshold

def c : Thr.Cst := ⟨18071,499320,79232546906643853709585826051,7621856389807382298299612528640,44144787456000,281474976710656000000000,326,1000000000,88⟩
def s3 : Nat := 1461528596088335050338405348383358172141967983804
def jb : Nat := 1123470
def row : Nat → Block
  | 0 => ⟨0,0,14076,997,160,0x819682520096819650080043819610ca00548196044200118195eac400228195c4c600338195b8020011819551d000888195450200118194f78c00678194b70a00578194aa0200118194900400238194830200118194348c006981940d4600348193cb4a005881936e8e007b81932c0a005981931e8200120192f64600368192db8400248192b346003581927d0800488192620400248192548200138192394400248192108600368191d9c800498191b08600378191189600cb81910ac2001281909b10009581908d02001381900e1200a9818fe3860039818fb8c60039818f630c0072818f1b0a0060818f0c820013818eefc40027818ee1420013818ec4440027818e9886003a818e324e0089818dbc50009d818d8108004f818d278c0077818cdc4a0064818c81cc0079818c72820014818c54440029818c2686003d818b9c9200b8818b6e46003e818b3fc6003e818b1146003e818ad2c80053818a844a0068818a74820015818a15cc007f8189c64a006a8189b642001581899644002b8188d4d801028188c48200168188a404002b8188730600418187ce5400dc81877b4a006e8187494600438187388200178187064600438186e484002d8186d3c200168186a106004481867f04002d818607ce009f8185e584002e8185a088005b81857e04002e818538c8005d8185048600468184e184002e8184acc600468184430c008d8183fc08005f818390cc008f818324cc00908182ee8600498182ca0400308182b7c200188182934400318182810200198182254a007a8181b64c009481817e46004a81816bc200198181464400328180fb0800648180c286004c81809c84003281808982001a818063840032817fdd8e00b3817f7d0a0081817ecd9200ea817e7ec80069817e4386004f817e07c6004f817cb12201ca817c73860052817c5f02001b817be30c00a5817bb9840037817ba4c2001c817b7b040038817b3c460054817b2742001c817ae8060054817abd840038817aa842001d8179e812010081797c0a00908178f90c00af8178b74600588178a102001d81785ec6005981781c0600588177ef84003c817768cc00b481770e4800788176c9c6005b81768546005c8176120a009a8175b508007c8175400a009c81752882001f817422d6015d8173dac600608173920600618173308800828172e706006281729d46006281726bc40042817252c2002181722104004381713ed2012e8170f28600658170d90200228170588a00ab81703ec20023816fbd0a00ad816f6e860069816f54420023816ed00a00b0816eb5820023816e6586006b816e2fc40047816d8dcc00a3,0,⟨121392541931812,121392541931965,-152,-49415392,-49415238,154⟩⟩
  | 1 => ⟨0,14076,21907,2179,160,0x81addc02000b81adab8c004081ad9b84001601ad8306002081ad6ac6002181ad6282000b81ad4a06002081ad39c4001681ad2146002181ad08c6002181acf006002081ace7c2000b81ac745c009a81ac428c004381ac3a42000b81ac2984001681ac2142000b01abd612006581abc544001681aba388002d81ab92c4001681ab7108002d81ab5786002281ab24cc004481ab13c4001781aafa46002281aac70c004481aabe82000b81aaad44001701aa714e005001aa460a003a81aa3d82000b01aa120a003a81a9f806002381a9ef82000b81a9c40a003a81a96c94007581a95206002381a94084001881a90b8c004681a8f106002401a8cd88002f81a8bbc4001881a89848002f81a88644001881a847ce005381a835c4001881a811c8003081a7e4ca003c81a7dbc2000c81a75c9c00aa81a75382000c81a73806002581a71c86002481a70a44001981a6c9ce005681a6924c004981a6640a003e81a63ec8003281a622c6002581a606c6002681a5d7ca003e01a5bb86002681a5b242000c01a5798c004c81a55d46002681a54a44001981a52dc6002681a507c8003381a4eb06002681a4d804001981a494ce005a81a44790006781a43e02000d81a42a84001981a40d86002781a403c2000d81a3c94c004e01a3b5c4001a81a39886002781a353ce005c81a34004001a81a31888003581a2e70a004281a2dd02000d81a2ab4a004381a28d46002781a28342000e81a26f44001a81a24748003681a22906002881a214c4001b81a20ac2000d81a1f684001b81a1d846002981a1b9c6002881a19148003781a17cc4001b81a17282000d81a13f8a004581a0f7ce005f01a0c40a004581a0b9c2000e81a0a504001b81a07b88003881a02850006f81a01dc2000e819fdecc0054819f6ad6009b819f4ac6002a819f4042000e819f2046002b819f0b04001c019f0042000f819ee046002a819eaa8a0048819e49920081019e084c0057819dbbce0066819da604001d819d8506002c819d5908003b819d16cc0058819cf586002d819cdf44001d819c910e0068819c6f86002d819c4dc6002d819c0a4c005a819be846002e819bd184001e819baf86002d819ba442000f819b8d44001f819b6b06002d819b1ace006b819af846002e819ae144001f819abe86002f819ab302000f819a9006002e819a0fd600ac819a0402000f8199bd4c005e8199a5c4002081998246002f81995e860030019952c2001081992f06002f81991704002081990b4200108198ab50008081987b080040819862c400218198568200108197f55000818197c488004281979f8600318197870400208196f29800c6,0,⟨91581430469078,91581430469391,-310,-112230244,-112229930,314⟩⟩
  | 2 => ⟨0,21907,27257,3361,160,0x81bd8ac2000881bd7ec4001081bd6c86001881bd428e003881bd244a002981bd1e42000881bce7d2004881bcd586001901bcc944001081bcc342000881bcb704001081bca4c6001901bc800c003181bc6dc6001881bc6782000881bc42cc003101bc240a002981bc1dc2000981bc0b46001881bbd392004a81bbb48a002a81bba1c6001981bb8908002101bb7646001981bb69c4001181bb6382000801bb50c6001981bb4444001101bb0594005381bae60a002a81baccc8002281bab9c6001981ba9a0a002b81ba93c2000881ba740a002a81ba6d82000981ba5a86001981ba3a8a002b81ba3442000881ba144a002b81ba0dc2000981b9edca002a81b9e742000981b9d406001a81b9b3ca002b01b98d0c003301b98682000981b9660a002b01b95286001a81b92b8c003481b92502000981b91804001181b8ea4e003d81b8d686001b81b8c984001181b8c2c2000981b88e50004681b8668c003581b852c6001a81b84c02000901b83ec4001281b82448002381b81046001b81b7db10004781b7c706001b81b7c042000981b77696006281b76246001b81b75b82000981b74746001b81b73306001b81b72544001281b71e82000981b6f60c003681b6ab16006401b67b0e004081b66686001c81b658c4001281b62f4c003781b62882000981b613c6001c81b60604001281b5ff02000a81b5ea46001b81b5dc44001301b5c786001b81b59dcc003881b581c8002581b57404001301b55808002581b542c6001c81b51fca002f81b518c2000a81b50a84001281b4d94e004281b4b5ca002f81b4aec2000a81b46ed2005581b45946001d81b44b04001381b4190e004381b3f50a003081b3edc2000901b3df84001381b3d842000a81b388d6006a81b37306001d81b35d06001d81b34008002701b32a06001d81b31b84001481b2fe48002781b2ef84001381b2d986001d81b2a60e004581b29744001481b29002000a81b2638c003b81b22850004f81b211c6001e81b1fb86001e81b1dd88002781b1c706001e81b1b804001481b1a186001e01b18388002981b16cc6001e81b1470a003281b13f82000a81b1198a003301b11202000a81b0ec0a003381b0e442000a01b0cd86001e81b0be44001581b0a746001e81b09f82000a81b08886001f81b07944001581b07182000a81b04b0a003381b03406001f81b0058c003e81afe688002981af90d6007281af8902000b81af7984001581af7182000a81af6204001581af4288002a81af0390005401aefb82000a81aeb452006081ae9c86001f01ae748a003581ae5c86002081ae5482000b81ae1490005681ae0c82000a81ade44a0036,0,⟨77645558158829,77645558159302,-444,-169701632,-169701158,474⟩⟩
  | 3 => ⟨0,27257,31418,4519,160,0x81c9b306001301c9964c002781c99182000681c9798a002081c974c2000681c96b44000d81c96642000681c95cc4000d81c94e46001381c94982000701c93b46001381c9230a002001c9014e002d81c8d5d2003a81c8bd8a002181c8aa08001a81c8a044000d81c891c6001301c88cc2000681c88304000d81c8439a005581c839c4000d81c82b06001481c82602000681c8088c002881c7fec4000d81c7f9c2000781c7cd52003b81c7c384000d81c7be82000781c7afc6001301c796ca002101c791c2000781c7790a002181c76a06001481c76502000781c75b44000d81c74c46001481c72e4c002881c72942000781c71f44000d81c71046001481c6fc08001b81c6ed06001481c6de06001481c6cec6001401c6881c005e81c68302000781c67904000e81c6558e002f81c63c0a002201c61d4c002981c61842000781c60906001481c5f986001401c5ef44000e81c5d08c002981c5cb82000781c5bc06001481c59d4c002a81c55f58005281c554c4000e81c54fc2000781c54544000e81c51692003e81c4f74c002a81c4e288001c01c4d2c6001581c4c844000e81c4b348001b81c4a8c4000e81c4840e003181c47446001601c46486001501c43512003f81c42a44000e81c41a86001581c40a86001681c3fa86001581c3f542000781c3d54c002a81c3c546001681c3bac4000e01c3954e003281c38a84000e81c37508001d81c354cc002b01c33a0a002481c329c6001581c32442000781c3094a002481c30402000881c2f3c6001581c2e8c4000f81c2d886001581c2c846001681c2a24e003381c29744000f81c291c2000781c2768a002481c26606001681c25048001d81c23fc6001681c234c4000f81c22f42000781c20e4c002c81c1f28a002581c1e206001601c1d186001601c1c0c6001681c1bb42000881c19a0c002c81c18946001781c16d8a002501c167c2000701c13592004381c1198a002601c0f7cc002c81c0f242000881c0e704000f81c0c50c002d81c0bf82000881c0ae86001681c0a344000f81c09d82000881c09244000f81c04e18005b01c04842000781c03746001701c02bc4001081c003ce003581bff844000f81bfe706001781bfe142000881bfad92004581bf8b0c002e01bf7f44000f81bf6848001f81bf56c6001781bf39ca002701bf3402000881bf2844000f81bf16c6001881bf1102000781beff86001881bef3c4000f81beee02000881bebf50003f81be8a52004601be8482000881be7884001081be6706001781be4f48002081be1fd0003f81be0e06001801be0802000881bdea4a002781bde442000881bd9cd8006081bd90c40010,0,⟨68972805270967,68972805271600,-564,-223508539,-223507905,634⟩⟩
  | 4 => ⟨0,31418,34729,5689,160,0x81d36c84000b81d368c2000581d360c4000b81d33914003581d3250a001a81d32102000681d30d0a001a81d30902000601d2f10c002081d2e904000a81d2e502000601d2d10a001a81d2b4ce002681d2acc4000b01d2a8c2000581d2908c002081d27c4a001b81d27046001081d26c42000681d2580a001b81d25402000581d23f8a001b81d23386001001d22746001181d21b06001081d21702000581d20ac6001101d20284000a81d1ea0c002181d1c552003181d1accc002181d19c48001681d17752003181d16f04000b81d162c6001181d15e82000581d15246001101d145c6001081d13d84000b81d13942000681d13104000b01d1140e002681d10bc4000c01d10782000581d0fb46001101d0cd56003d01d0c0c6001081d0bcc2000681d0a7ca001c81d09708001681d08e84000b81d068d2003381d064c2000501d04f8a001c01d03ec8001781d03644000b81d029c6001101d00c0e002781cff70a001d81cfe608001681cfd0ca001d81cfc406001181cfb746001181cfaa86001181cfa642000581cf9986001181cf840a001d81cf7746001181cf6608001781cf5946001181cf4c46001101cf43c4000b81cf3f82000681cf2a0a001d81cf25c2000681cf0bcc002201cf0344000c81cef646001181cee946001181cee502000681ced806001181cecb06001281ceb54a001c81ce8e52003581ce7cc8001781ce7404000b81ce6706001281ce5588001781ce4cc4000c81ce4882000681ce13d8004681cdfdca001d01cdf982000601cdf0c4000c81cde386001181cdd1c8001881cdbbca001d81cdb742000681cda14a001e81cd8f88001781cd74cc002481cd5e8a001d81cd5a42000681cd43ca001e01cd3f82000681cd3684000c81cd2906001201cd1748001881cd09c6001281ccfc46001181ccf344000c81cce606001281ccd408001881ccab92003681cca284000c01cc79d2003781cc7542000681cc6786001201cc5e84000c01cc4c48001801cc35ca001e81cc2806001381cc080e002a81cbeccc002581cbe384000c01cbd5c6001281cbb5ce002b81cba806001201cb9ec4000d01cb9a02000681cb830a001e81cb7e82000781cb678a001e81cb62c2000781cb5506001281cb4bc4000c81cb3dc6001381cb3902000681cb2b46001381cb2204000c81cb060c002581caf806001381cae588001981cad786001281cac986001381cab20a001f81ca9f48001981ca9604000d01ca9142000601ca79ca001f81ca4f92003981ca4146001381ca3c82000681ca3304000c01ca120e002d81ca03c6001381c9f586001381c9ddca001f81c9cac8001a81c9c144000c,0,⟨62889358809978,62889358810771,-674,-274419374,-274418580,794⟩⟩
  | 5 => ⟨0,34729,37242,6833,143,0x1dacb44000881dabd88001381daa8cc001b81da9e46000e81da9406000e01da8986000e81da6a52002981da6344000a01da5906000e81da2f18003781da2b82000581da2484000901da1a06000e81da0f86000e01da0c02000501d9fa8a001781d9f702000581d9f004000a81d9e586000e81d9ccce002081d9c5c4000a01d9c242000481d9b7c6000f81d9b0c4000981d9a606000e81d99808001381d99104000901d98646000e01d982c2000581d96d8c001d81d96306000e81d95bc4000981d93bd2002b81d9230e002181d91bc4000a01d91106000e81d90646000e81d902c2000581d8f806000e81d8ed46000e81d8e644000a01d8e282000581d8d0ca001881d8cd02000481d8bb4a001881d8b782000581d8acc6000e81d8a584000a81d89748001381d88c86000f01d88544000981d88182000581d86f8a001881d86108001301d85646000f81d84f04000a81d84b82000481d84086000f81d83944000a81d81892002b81d81502000581d80a06000e01d7f44c001e81d7e946000e81d7cc10002781d7c106000f81d7a052002c01d7868e002201d77b86000f81d77404000901d77082000581d75310002881d74f42000581d731d0002781d72e02000581d71b8a001901d70cc8001381d70544000a81d70182000501d6fa44000a81d6ef06000f81d6d50e002301d6ac16003681d69d08001481d691c6000f81d68a44000a81d67f06000f81d67008001481d65d4a001981d65206000f81d64e42000581d646c4000a81d62c8e002381d62146000f01d615c6000f81d60e44000b01d60306000f01d5ff42000581d5ec4a001981d5dd08001481d5b356003881d5af82000581d5a406000f81d58d4c001f81d581c6000f01d57646000f01d557d0002981d55402000581d540ca001a81d529cc001e81d50ece002481d50704000a81d4f00c001f81d4e088001581d4d506000f01d4cd44000b01d4c186000f81d4bdc2000581d4b604000b81d4aa86000f81d49ac8001581d48f46000f81d48386001081d47bc4000a81d47006001081d46c42000581d458ca001a81d454c2000501d44d04000b81d41a5a004381d40e86001081d40684000a01d3fac6001081d3f6c2000501d3eb06001001d3df46001081d3d744000a81d3bfcc002081d3bbc2000581d3b006001081d3a406001081d38490002a81d374880015,0,⟨58286189521878,58286189522831,-776,-322747718,-322746764,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 37241 18071 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0xb69e005b33802d8f6016c2780b5f7c05aca802d5a8816a7e40b522405a74102d27b0168c700b445c059d7502ce4001670140b361c0597a602cb5501658b00b2a5c0591ad02c7918163a800b1b32058d1502c53e81627dc0b0d9a05842002c029815fce80afa06057be502bd1b015dfc40aed9a05751302b9aa815c3f40adc0c056b9f02b44a01598700ac87c0562fd02af968157a240ab932055aa502acaa81562b00aaaae05514602a84b8153cd80a9a42054b0702a52901520c00a8c1205426502a017814fdc00a7a64053aed029b8b814d3040a5b2c052cc60293eb81495500a4748052037028f3e0146be80a2b340513c802896e81444140a1a90050a6e02844101416600a093a04ffa5027f51813e61409eaac04f337027773813ae7009d2c604e60202714981377a009b4ac04d7ed026b5a813421009996c04c38f02606f012fe0c09798a04b2e30255c4012a820094dfc04a25b025065012700c092e4004921f0244c18121efc0904ba047eb2023e6b011e44c08dab80460f5022f6901169e808b08a044ce20225438110d3c0877aa0436b30217610109a0408475c0414f80208f301021ac0803b203e91d01f0be00f764007aafc03d15701e46400e9f18073aa0038c9601c35a00de9b406cd1c035f7f01a46480cbd60063902000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 37242 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 37242 0 0 [(b0,0),(b1,14076),(b2,21907),(b3,27257),(b4,31418),(b5,34729)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 37242 (word i)
noncomputable def thWf (i : Nat) := high 37242 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 25588968413955997050 s3 18071 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 37241 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 37242 * sg i else 37241+1-37242) (sA i) (sB i) (sp i)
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
end PrimeAP.Th89

noncomputable section
namespace PrimeAP.ThrQ89
open CutSound.PagesQ9 PrimeAP.Th89

def P : Plan := ⟨18071,499320,37241,37242,1⟩
def seed128 : Nat := 340301197742821316802079404596314477816
theorem unit128 : EdgeG.Covers 128 18071 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7852000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999989896242) (vN := 7852292816701) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 540657 9849956801719 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 18071 540657 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 89 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 89 P 326 tlWf thWf :=
  ThrGen.o2_gen 89 P c 326 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ89
end
end

section
/-! Final interval checks for the cyclic group modulo 89. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 89 at mesh 18071. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue89

theorem cover : Edge.Covers 54213 1 (Edge.unit Pilot.Q89.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 89 (Cyclic.tab 89) SegCert.pm (SegCert.ck 89) Pilot.Q89.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 18071 1400015 1000000000 67968 306523 187772 1 0 203905 1123471 :=
  SegCert.window 1000010868 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 89).nc).map
    (fun x => S1DigQ.rowI 89 ((Cyclic.tab 89).res.getD x 0))).Perm Pilot.Q89.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 89 Pilot.Q89.seed 1000000001 67968 27 203905 1123471 306523 20
    Pilot.Q89.us Pilot.Q89.cfg Pilot.S89.s89 (Pilot.WordsP.hsOf Pilot.Q89.rs) (Pilot.Q89.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q89.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 89 54213 1000000001 67968 203905 1123471 306523 20
    Pilot.Q89.cfg Pilot.S89.s89 (Pilot.WordsP.hsOf Pilot.Q89.rs) Pilot.S89.l89 :=
  (SegCert.contexts (lw := 2508) (Pilot.Q89.rs.map Prod.snd) cover Pilot.S89.ok89 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q89.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 89 54213 1000000001 27 Pilot.Q89.cfg Pilot.Q89.us Pilot.S89.s89 :=
  (SegCert.contexts (lw := 2508) (Pilot.Q89.rs.map Prod.snd) cover Pilot.S89.ok89 check rfl).2

end PrimeAP.Glue89
end

namespace PrimeAP.SplitB89
open Pilot.Nd89

theorem hG89 : Pilot.ChainH.cstU 44 30 400628 332661 264694 196728 128760 60794 (fun cu =>
    Pilot.CheckP.bodyGT 44 30 25 81 30 400627 332659 264691 196724 128755 60788 cu
      (Pilot.Q89.wr 1) (Pilot.Q89.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q89.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB89

namespace PrimeAP.SplitRec89
open Pilot.Nd89

theorem plan : SplitRec.Plan Pilot.Check95.p89 pP 44 37247 2640 2376 30 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 2640 44 30 37247 pP.cs
    (SplitRecC2.obGs 44 30 25 332661 81 30 400627 332659 264691 196724 128755 60788 400628 264694 196728 128760 60794 (Pilot.Q89.wr 1) (Pilot.Q89.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 98343344 xGL4.val) (Pilot.CheckP.fldAt 0 98343344 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 2376 44 27 37247 pP.cs
    (SplitRecC2.obRt 1 44 27 400628 332661 264694 196728 128760 60794 false true true (Pilot.Q89.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88510136 xR1L4.val) (Pilot.CheckP.fldAt 0 88510136 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec89 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 89 Pilot.Check95.p89 (Cyclic.tab 89) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p89 (Pilot.Check95.p89.outs Pilot.Q89.o89) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 89).J,
        NdG.RecP Pilot.Check95.p89 Pilot.Q89.o89 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q89.wr 1).A) (B := (Pilot.Q89.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec89

noncomputable section
open CutSound

namespace PrimeAP.Inst89G

def D89 : CutSound.PDesc.PDesc :=
  ⟨18071, 1400015, 67968, 306523, 187772, 1, 0, 203905, 1123471, 44, 30, 9, 27, 9, 27, 81, 25, 2508,
   400628, 332661, 264694, 196728, 128760, 60794, 400627, 332659, 264691, 196724, 128755, 60788, 2376, 2640⟩

abbrev Box89 := WordPair.Box D89 Pilot.Q89.o89

theorem layout89 : WordPair.Layout 89 D89 Pilot.Check95.p89 Pilot.Q89.o89
    true true true true true false Pilot.Fw89.f0.val Pilot.Fw89.f1.val Pilot.Fw89.fT.val where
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

theorem inputs89 : WordPair.Inputs D89 Pilot.Q89.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q89.rs) Pilot.S89.l89 1320
    Pilot.Fw89.f0.val Pilot.Fw89.f1.val Pilot.Fw89.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw89.f0.property
  hF1 := Pilot.Fw89.f1.property
  hFT := Pilot.Fw89.fT.property

theorem lowCert89_of (hn : PrimeAP.BridgeP.NodeSoundP 7852000000000 Pilot.Check95.p89 Pilot.Q89.o89 326)
    (B : Box89) : PrimeAP.LowCert 7852000000000 89 :=
  WordPair.lowCert layout89 inputs89 Glue89.WC Glue89.TC Glue89.FC Glue89.T Glue89.perm
    rfl rfl (LongCert.mono LongQ89.longCert (by decide)) hn B

end PrimeAP.Inst89G

end

/-! Packed node certificates for modulus 89, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst89N
open NodeCert Pilot.Nd89 Pilot.Q89 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 89, XsP, R1P, ThrQ89.P, Th89.tlWf, Th89.thWf, pairs 44⟩
def u0 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 0) = true} := ⟨(), by decide +kernel⟩
def u1 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 1) = true} := ⟨(), by decide +kernel⟩
def u2 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 2) = true} := ⟨(), by decide +kernel⟩
def u3 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 3) = true} := ⟨(), by decide +kernel⟩
def u4 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 4) = true} := ⟨(), by decide +kernel⟩
def u5 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 5) = true} := ⟨(), by decide +kernel⟩
def u6 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 6) = true} := ⟨(), by decide +kernel⟩
def u7 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 7) = true} := ⟨(), by decide +kernel⟩
def u8 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 8) = true} := ⟨(), by decide +kernel⟩
def u9 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 9) = true} := ⟨(), by decide +kernel⟩
def u10 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 10) = true} := ⟨(), by decide +kernel⟩
def u11 : {_u : Unit // NodePack.verify data 11 (NodePack.atJob data 11 11) = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem ran : NodePack.Run data 11 0 (jobs (NodePack.metaRows data 11)).length := by
  have hr := (NodePack.join (NodePack.join (NodePack.join (NodePack.one u0.property) (NodePack.join (NodePack.one u1.property) (NodePack.one u2.property)))
    (NodePack.join (NodePack.one u3.property) (NodePack.join (NodePack.one u4.property) (NodePack.one u5.property))))
    (NodePack.join (NodePack.join (NodePack.one u6.property) (NodePack.join (NodePack.one u7.property) (NodePack.one u8.property)))
    (NodePack.join (NodePack.one u9.property) (NodePack.join (NodePack.one u10.property) (NodePack.one u11.property)))))
  rw [show (jobs (NodePack.metaRows data 11)).length = 12 by decide +kernel]
  exact hr

set_option maxHeartbeats 4000000 in
theorem C89 : NdG.NdCtx 89 p89 (Cyclic.tab 89) pP ThrQ89.P 15 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p89 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 11) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p89.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p89.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o89.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p89.hs)
    [NdRec1G.RB p89 o89 (Cyclic.tab 89) 0, NdRec1G.RB p89 o89 (Cyclic.tab 89) 1] :=
  NdRec1G.box_of (p := p89) (o := o89) (t := Cyclic.tab 89) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o89).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o89).trans (wa 2))

theorem nodeSound89_r {Kc KA : ℕ}
    (C : NdG.NdCtx 89 p89 (Cyclic.tab 89) pP ThrQ89.P Kc KA)
    (hrec : Recs data p89 o89) :
    BridgeP.NodeSoundP 7852000000000 p89 o89 326 :=
  NodePack.sound data 11 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ89.o1 ThrQ89.o2

end PrimeAP.Inst89N
end

namespace PrimeAP
theorem low89 : LowCert 7852000000000 89 :=
  Inst89G.lowCert89_of (Inst89N.nodeSound89_r Inst89N.C89
    (SplitRec89.hrec89 Inst89N.C89)) ⟨SplitB89.hG89, SplitB89.pos2⟩
end PrimeAP
end

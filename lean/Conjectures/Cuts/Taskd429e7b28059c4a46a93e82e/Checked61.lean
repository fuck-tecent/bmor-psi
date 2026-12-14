import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N61
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 61. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th61
open Pilot Threshold

def c : Thr.Cst := ⟨26500,732222,79231152312656943584444005521,5223968986272475507823329935360,44144787456000,281474976710656000000000,356,1000000000,60⟩
def s3 : Nat := 1461520021114918058332922769904629177540765696827
def jb : Nat := 1647499
def row : Nat → Block
  | 0 => ⟨0,0,20641,997,160,0x82541e9200dc8253d50800638253784a007b825365c20019825340c40031825308c6004b8252f60200198252605000c882524d4200198251dc0c009782517d4a007e82516a02001a82514404003282513102001a8250be0c009982508446004d825023ca0081824f9bce00b5824f3a0a0083824f2642001a024eeb86004e824ec4040035824e88c6004f824e39880069824e11c40035824dfe02001b824dd6440035824d9a460050824d4a08006b824d0dc60050824c2ed60129824c1a82001c824b769000da824b6202001b824aa81200f9824a69860053824a2ac600538249ad0c00a88249438a008d82492e42001c8249040400398248eec2001c8248c44400398248844600558247ee0e00c88247415000e78246ea080074824666cc00af8245f8ca00928245740c00b282455dc2001d82453144003c8244ee460059824423d2010e8243e006005a82439bc6005b82435786005b8242fbc8007a824288ca009a824271c2001e8241e6cc00ba8241720a009b82415ac2002082412bc4003e82401018017a823ff8420020823fc8840040823f80860060823e8f540142823e158a00a2823dcc060062823db3820021823d69c60062823d38440042823d1f820021823cd5460063823ca3840042823bf48e00e9823bc2440043823b5d480087823b2ac40044823ac5080087823a78460066823a450400458239f7c6006782395ccc00cf8238f488008a8238574c00d28237b90c00d382376946006b823733c400478237194200238236e38400488236c8c200238236420a00b482359f4c00d982354d86006d8235320200258234fb44004982348d08009382343a06006f82340284004a8233e68200258233aec4004a8232ea4e010682325cca00bd82315b5201578230e7c8009a823090c60074823039860075822e42a2029e822de8860078822dca820028822d14cc00f2822cd7c40052822cb9420028822c7c040052822c2006007b822c01020029822ba486007c822b66440052822b4742002a822a2d12017882298e8a00d38228cecc010082286e06008182284dc2002b8227ec86008282278ac60082822749440057822683cc01088225ff0800b182259ac6008682253606008682248d0a00e1822404c800b68223590a00e582233682002e8221b71601ff82214d06008d8220e286008e822053c800bf821fe8060090821f7b860090821f33040061821f0e820030821ec5840062821d79d201ba821d09c60095821ce4420032821c284a00fb821c02420033821b440a00fe821ad0c60099821aaa4200338219e88a01038219c182003482194c46009c8218fd84006982180fcc00ee,0,⟨122844245624554,122844245624707,-152,-72494600,-72494446,154⟩⟩
  | 1 => ⟨0,20641,32345,2179,160,0x8276af90007e8276a3c2000f827668ca004f82765d020010827615cc005f8275fe04001f0275da4600308275b68600308275aa820010827586c6002f82756ec4002082754ac60030827526c60030827502c600308274f6c2001182744d5c00e18274044c00628273f80200108273df8400218273d382001082734c9600b482731b4800428273028400218272d10800428272abc600318272614c0064827248440021827222c600328271d7cc00648271cb0200118271b2040021027159ce007602711a8a005482710e0200110270ce8a00548270a846003382709b82001182705bca0055826fdb9400ab826fb4c60034826f9b040022826f4d8c0068826f26860034026ef2880045826ed8840023826ea4480046826e8a040022826e2e4e007b826e14040023826ddf480046826d9d0a0058826d8fc20012826cd55c00f9826cc8020011826c9fc60036826c77860036826c5c840024826bfe4e007e826baccc006c826b68ca005b826b32480048826b09460037826ae0060037826a9b4a005c026a72060037826a644200128269e79200a68269cbc400258269a206003882696a08004b8269400600388269240400258268c18e00838268509000978268424200138268260400268267fb4600398267ed0200138267974c007202677a84002682674f86003a8266eace00868266cdc4002782669408004d82664b4a006182663cc200138265f3ca00618265c7c6003b8265b942001482659bc4002782656108004e826534c6003b8265174400278265088200148264eac400288264be46003b826491c6003b8264564800508264384400288264294200148263de4a00648263750e008c82631a4c00798262fbc400298262bf080051826244d000a38262358200148261d90c007b82612ed600e382610046003f8260f08200148260c1c6003f8260a284002a026092c20014826063c6003f8260150a0069825f86d200be025f270c007f825eb70e0096825e9704002a825e66c60041825e26480056825dc50c0082825d94060041825d7384002b825d010e0099825ccfc60041825c9e460042825c3b4c0085825c09860042825be844002c825bb6460043825ba5820016825b8404002d825b51c60043825adc4e009d825aa9860043825a87c4002d825a54c60044825a43c20017825a10c600448259549600fb8259434200178258dbcc008a8258b904002e825885060046825850c6004502583f42001782580b0600468257e804002f8257d64200178257499000bc825702c8005e8256df4400308256cd82001782563f1000bf8255f748005f8255c146004882559d4400308254c3980122,0,⟨93033134161820,93033134162133,-310,-164608633,-164608319,314⟩⟩
  | 2 => ⟨0,32345,40215,3389,160,0x28e1402000b828de84a003a828ddf82000c828d7658008c828d64c40018828d5c02000b828d4a840018828d30060023828cf20e0053828cc5ca003b828cbd02000c828c6d12006a828c52460024828c37860024828c25840017828c0ac60024028bd50c0048828bba060024828bb102000c828b7b0c0048028b4e0a003c828b44c2000c828b29c60024828ad812006d828aaa8a003d828a8f460024828a6ac80031028a4f460024828a3d040019828a33c2000c828a060a003d0289a9d4007b82897b8a003e82895688003182893ac6002582890c4a003e82890302000c8288d48a003f8288cb02000c8288af0600258288804a003f82887702000c8288480a003f82883e82000c82880f8a003f82880602000d8287e9c600258287ba8a003f028781cc004c02877842000d028765440019828748c6002602872c0600268286f2cc004d8286e942000c8286d644001a8286930e005982867646002782866304001a82865942000c82860c5000678285d20c004e8285b50600278285ab42000d828570cc004d8285538600278285055000698284e80600278284de02000d828471d6009082845446002882844a42000d82842c86002882840ec600278283fb04001b8283f102000d8283b58c00508283479600920283014e005e8282e30600288282cec4001b8282924c005182828842000d828269c6002982825584001b82824b42000d82822d06002982821884001b0281fa0600298281bccc0051828193c8003782817f44001b0281564800378281378600298281040a00458280f9c2000e8280e504001b82809c8e006102807d86002982806884001c82805e42000e82800052007d827fe106002a827fcc04001c827f828e0062827f4dca0046827f4342000e027f2e44001c827f2382000e827eaf16009c827e8f06002a827e6f46002b827e44880039027e2446002b827e0f04001c827de4080039827dce84001d827dae46002b827d62ce0065827d4d04001d827d4242000e827d014c0057827caa100074827c8946002c827c6886002b827c3cc8003b827c1bc6002c827c05c4001d827be4c6002c827b978e0067827b600a004a827b5502000f827b1d4a004a027b1242000f827ada8a004a827acf42000f027aadc6002d827a9744001e827a75c6002d827a6a82000f827a48c6002d827a3244001e827a2702000f8279ee8a004b8279cc86002d8279888c005b82795b08003c8278dd5600a88278d202000f8278bb04001f8278af82000f82789884001f82786a88003d82780e10007b02780282001082779a12008b82777706002f02773c8a004e82771946002f82770dc2000f,0,⟨78554015118187,78554015118660,-450,-252725135,-252724661,474⟩⟩
  | 3 => ⟨0,40215,46230,4561,160,0x829fa686001c829f9186001c829f6eca002e829f52c80026829f45040012829f3006001c029f060c0038829eff02000a829edbca002e829ed4c2000a829ec6c40013829ebfc20009829eb1840013829e9c86001c829e95820009029e8046001c829e5d0a0030029e2b8e0042829deb920055829dc80a002f829dab880026829d9d440013829d87c6001d029d80820009829d72440013829d151a007d829d06c40013829cf106001d829cea020009829cbecc003a829cb0440013829ca902000a829c67d20057829c59440013829c5202000a829c3c46001d029c180a0030029c10c2000a829bec4a0030829bd646001e829bcf020009829bc0840014829baa86001d829b7e8c003b829b7742000a829b68840013829b5286001e829b35080027829b1f06001d829b08c6001e829af2c6001d029a8b1c008b829a83820009829a74c40014829a408e0046829a1b4a00310299ee8c003c8299e702000a8299d086001e8299ba06001e0299ab04001482997dcc003c82997642000a82995fc6001f8299328c003c02990c8a00328298d78e00478298c84400148298c0c2000a8298b184001582986d12005b82983f4c003d82982088002902980986001f8297fa4400148297db8800298297cc0400158297964e004882977f06001e029767c6001f02972212005d8297128400158296fb46001f8296e406001f8296cc86001f8296c4c2000b8296960c003e82967e86001f82966ec4001582962852005e829608c8002a8295d98c003f0295b20a003582959a46002082959282000a82956aca0035829562c2000b82954b06001f82953b04001682952346001f82950b4600208294d38e004b8294c38400158294bb82000b8294938a003582947b46002082945b48002b82944306002082943304001682942b02000b8293fa8c00408293d20a00368293b9c600200293a186002102938906002082938102000b8293500c004182933786002182930eca003602930682000b0292bcd20063829293ca003782925a0e004c8292498400168292180c004382920f82000b8291f6c600218291e64400168291ddc2000b8291cd44001682916958008502916102000c829147c600210291370400168290fc8e004f8290eb8400168290d24600228290ca02000b0290b904001682907e0e004f82904b4c004402903a44001682901848002e828ffec60022828fd44a0038028fcbc2000c828fbac40017828fa1060022828f9882000b828f7ec60022828f6dc40017828f6502000c828f2090005b828ed2d20068028eca42000b828eb9040017828e9f060023828e7c48002e828e36d0005d828e1cc60023,0,⟨69810958939727,69810958940360,-572,-333026930,-333026296,634⟩⟩
  | 4 => ⟨0,46230,51136,5723,160,0x82ae0f84000f82adeccc002f82ade702000782add5c6001882adc446001782ad95d0003e82ad7e88001f82ad7304000f82ad6d02000882ad6184001082ad2714004d82ad0a0a002782ad0402000882ace6ca002782ace0c2000802acbdcc002f82acb204001082acac02000702ac8e8a002882ac654e003782ac5984000f02ac53c2000882ac304c003082ac128a002782ac00c6001882abfac2000882abdd4a002782abd742000882abb98a002882aba7c6001802ab95c6001782ab83c6001882ab7e02000882ab6c06001882ab3c50004082ab0652004882aae20c003082aaca08002082aa93d2004882aa87c4001182aa7586001882aa6f82000882aa5d46001802aa4b06001882aa3f04001082aa3902000982aa2cc4001002aa024e003882a9f604001182a9ddc8002002a99a96005a02a99482000802a98844001082a98202000882a9638a002982a94ac8002182a93e84001082a90752004a82a90102000802a8e24a002a02a8c988002082a8bd04001182a8aa86001902a87f4e003a82a8600a002982a84748002182a8280a002a82a81586001982a802c6001982a7f006001982a7e9c2000882a7d706001982a7b7ca002a82a7a4c6001982a78bc8002182a778c6001902a76c44001182a76602000802a75984001182a75302000982a7338a002a82a72d42000882a7078c003382a6e7ca002a82a6d4c6001982a6ce82000982a6bb46001982a6a846001982a6888a002b82a64f52004c82a635c8002282a628c4001182a615c6001a82a5fc08002282a5ef44001182a5e8c2000982a59bd8006782a57b8a002b02a56806001982a554c6001a82a53ac8002382a51a8a002b82a51402000882a4f38a002c82a4d988002282a4b28c003482a4920a002c82a48b82000982a46aca002b02a46442000982a45704001182a44386001b02a42948002382a41586001a82a401c6001a82a3f4c4001282a3e106001a82a3c688002382a38b52004f82a37e04001202a34252004f82a33b82000982a327c6001b02a31a84001202a2ffc8002302a2ebc6001b02a2de84001282a2ca86001a82a29bce003f82a2738c003582a26604001282a222d4005a82a20e86001b02a20104001202a1fa42000982a1d88a002d82a1d1c2000982a1b00a002d82a1a942000982a19506001b82a18744001282a17306001b82a16c42000982a157c6001b82a14a44001382a1214c003682a10cc6001b82a0f188002582a0dd06001b82a0c846001c82a0a60a002d82a08a88002582a07cc4001202a07602000a02a0538a002d82a01592005382a000c6001c829ff9c20009829febc40013029fbb4e0040,0,⟨63666529723683,63666529724476,-684,-409113478,-409112684,794⟩⟩
  | 5 => ⟨0,51136,54800,6887,145,0x82b8d402000482b8c506001402b8bac4000e82b8978e002f82b88d84000d82b88882000782b87e44000d82b86f46001582b84bce002f02b841c4000d82b82d88001b82b80f0c002982b7ffc6001482b7f086001402b7e146001582b7b392003d82b7a944000e02b799c6001482b75c98005282b75742000782b74d04000d82b72e4c002902b72942000702b70f8a002282b70a42000782b70004000e82b6f086001582b6cc8e003082b6c244000e02b6bd02000682b6ad86001582b6a344000e82b693c6001582b67f08001b82b67484000e02b66506001502b65fc2000782b640cc002982b63106001582b626c4000e82b5f7d2003e82b5d34e003182b5c8c4000e02b5b906001582b5a986001582b5a442000782b59486001582b584c6001582b57a44000e02b57502000782b55aca002382b55582000782b53b4a002382b535c2000782b52606001582b51b84000e82b50688001c82b4f686001502b4ec04000e82b4e6c2000882b4cc4a002382b4b708001c02b4a746001582b49c84000e82b49742000782b48746001682b47cc4000e82b44cd2004082b44782000782b43786001502b4178c002b82b40746001582b3dc90003982b3cc86001682b39c12004002b38c06001602b37688001d02b36646001582b35b84000e02b35602000882b32b10003982b32582000782b2fa50003a82b2f4c2000782b2d98a002502b2c408001d82b2b904000e82b2b382000702b2a8c4000f82b29846001682b2724e003302b23616005082b22048001d82b20fc6001682b204c4000f82b1f446001582b1de48001e82b1c2ca002482b1b246001682b1acc2000882b1a1c4000f82b17b0e003382b16a86001602b159c6001682b14ec4000f02b13e46001602b13882000882b11cca002582b106c8001d82b0c996005282b0c3c2000782b0b306001782b0918c002c82b080c6001702b07006001602b04350003c82b03d82000782b0218a002682afffcc002d82afd84e003582afcd04000f02afb648001e82afab04000f82af9448001e82af8346001702af7804000f02af6706001682af6142000882af5604000f82af4506001782af2e48001e82af1d06001782af0c06001782af0084000f82aeef86001782aee9c2000782aecd4a002782aec782000702aebc04000f82ae719a006482ae6046001782ae54c4000f02ae4386001782ae3d82000802ae1b0c002e,0,⟨58934491909352,58934491910305,-790,-482854708,-482853754,954⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 54799 26500 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 6).flatMap sp
def logs : List Nat := log25 154 0x10bcbe085bdb042cfa021602810ad8408523b042822821392c1099f2084a4f04237982110f01085bc083bf1041d45020e7581070d808336c0418fd820c508105f9c082aaa04137882098c41049600823ee0410100207d7010356e0816cc04089c8203e701018ba080aba04042082013b81006820800b903ff1581feaec0fecc407f2dc03f73301fab200fd01407e63303f04e81f7eb00fb9aa07d9f703ec0501f5c480fa46007cc3a03e59c81f24d00f8c4c07c31003e10381efb980f777c07b66803d99481ec8480f5d8e07ab7303d2e981e89980f2fc80796b403c7bb81e2f200f129c07844903c0df01df2680ee97207720d03b85a81db8000ed10807645603b0c281d74fc0eb79e07548503a98501d2e280e8ace07424a039dfc01cdc900e67c4072eed0394f201c8c300e3ba0071a46038c3e81c3da00e13a806fc68037c3b81bd9e40de4e806e3f5036c9681b5be40da50a06cbb80364b581b09a80d767e06b3e90353a481a92c80d399a06976c034a5981a3cb80cfc00066bd1033457019893c0cbe26064e6003257681901580c6ac0062dd903111981858640c23ea05fc6202fbf1017a7e80bc0b005bc1302d871016ac840b3e9805993602c654815c7b80ab882054ceb029a31814af0c0a338204f24402687b012ae9809200e000000 ++
  (List.range 6).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 54800 (sp i)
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
noncomputable def w0 : {v : Nat // v = glue 54800 0 0 [(b0,0),(b1,20641),(b2,32345),(b3,40215),(b4,46230),(b5,51136)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 54800 (word i)
noncomputable def thWf (i : Nat) := high 54800 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 17538506441026020450 s3 26500 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 54799 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 54800 * sg i else 54799+1-54800) (sA i) (sB i) (sp i)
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
end PrimeAP.Th61

noncomputable section
namespace PrimeAP.ThrQ61
open CutSound.PagesQ9 PrimeAP.Th61

def P : Plan := ⟨26500,732222,54799,54800,1⟩
def seed128 : Nat := 340295208007256339562504018059854914805
theorem unit128 : EdgeG.Covers 128 26500 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 7908000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999997751999) (vN := 7908076226690) unit128 (by decide)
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
theorem topOk : EdgeG.edgeOk 128 seed128 791117 9229921856104 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 26500 791117 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 61 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 61 P 356 tlWf thWf :=
  ThrGen.o2_gen 61 P c 356 tlWf thWf 6 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 6) (F := sp)) chks
end PrimeAP.ThrQ61
end
end

section
/-! Final interval checks for the cyclic group modulo 61. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 61 at mesh 26500. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue61

theorem cover : Edge.Covers 79500 1 (Edge.unit Pilot.Q61.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 61 (Cyclic.tab 61) SegCert.pm (SegCert.ck 61) Pilot.Q61.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 26500 1400007 1000000000 99671 449496 275356 2 1 299015 1647500 :=
  SegCert.window 1000004604 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 61).nc).map
    (fun x => S1DigQ.rowI 61 ((Cyclic.tab 61).res.getD x 0))).Perm Pilot.Q61.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 61 Pilot.Q61.seed 1000000001 99671 27 299015 1647500 449496 20
    Pilot.Q61.us Pilot.Q61.cfg Pilot.S61.s61 (Pilot.WordsP.hsOf Pilot.Q61.rs) (Pilot.Q61.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q61.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 61 79500 1000000001 99671 299015 1647500 449496 20
    Pilot.Q61.cfg Pilot.S61.s61 (Pilot.WordsP.hsOf Pilot.Q61.rs) Pilot.S61.l61 :=
  (SegCert.contexts (lw := 1680) (Pilot.Q61.rs.map Prod.snd) cover Pilot.S61.ok61 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q61.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 61 79500 1000000001 27 Pilot.Q61.cfg Pilot.Q61.us Pilot.S61.s61 :=
  (SegCert.contexts (lw := 1680) (Pilot.Q61.rs.map Prod.snd) cover Pilot.S61.ok61 check rfl).2

end PrimeAP.Glue61
end

namespace PrimeAP.SplitB61
open Pilot.Nd61

theorem hG61 : Pilot.ChainH.cstU 30 29 587682 488012 388342 288673 189002 89333 (fun cu =>
    Pilot.CheckP.bodyGT 30 29 25 81 29 587681 488010 388339 288669 188997 89327 cu
      (Pilot.Q61.wr 1) (Pilot.Q61.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q61.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB61

namespace PrimeAP.SplitRec61
open Pilot.Nd61

theorem plan : SplitRec.Plan Pilot.Check95.p61 pP 30 54805 1740 1620 29 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 1740 30 29 54805 pP.cs
    (SplitRecC2.obGs 30 29 25 488012 81 29 587681 488010 388339 288669 188997 89327 587682 388342 288673 189002 89333 (Pilot.Q61.wr 1) (Pilot.Q61.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 95368380 xGL4.val) (Pilot.CheckP.fldAt 0 95368380 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 1620 30 27 54805 pP.cs
    (SplitRecC2.obRt 1 30 27 587682 488012 388342 288673 189002 89333 true true true (Pilot.Q61.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 88791780 xR1L4.val) (Pilot.CheckP.fldAt 0 88791780 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec61 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 61 Pilot.Check95.p61 (Cyclic.tab 61) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p61 (Pilot.Check95.p61.outs Pilot.Q61.o61) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 61).J,
        NdG.RecP Pilot.Check95.p61 Pilot.Q61.o61 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q61.wr 1).A) (B := (Pilot.Q61.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec61

noncomputable section
open CutSound

namespace PrimeAP.Inst61G

def D61 : CutSound.PDesc.PDesc :=
  ⟨26500, 1400007, 99671, 449496, 275356, 2, 1, 299015, 1647500, 30, 29, 9, 27, 9, 27, 81, 25, 1680,
   587682, 488012, 388342, 288673, 189002, 89333, 587681, 488010, 388339, 288669, 188997, 89327, 1620, 1740⟩

abbrev Box61 := WordPair.Box D61 Pilot.Q61.o61

theorem layout61 : WordPair.Layout 61 D61 Pilot.Check95.p61 Pilot.Q61.o61
    false true true true true true Pilot.Fw61.f0.val Pilot.Fw61.f1.val Pilot.Fw61.fT.val where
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

theorem inputs61 : WordPair.Inputs D61 Pilot.Q61.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q61.rs) Pilot.S61.l61 870
    Pilot.Fw61.f0.val Pilot.Fw61.f1.val Pilot.Fw61.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw61.f0.property
  hF1 := Pilot.Fw61.f1.property
  hFT := Pilot.Fw61.fT.property

theorem lowCert61_of (hn : PrimeAP.BridgeP.NodeSoundP 7908000000000 Pilot.Check95.p61 Pilot.Q61.o61 356)
    (B : Box61) : PrimeAP.LowCert 7908000000000 61 :=
  WordPair.lowCert layout61 inputs61 Glue61.WC Glue61.TC Glue61.FC Glue61.T Glue61.perm
    rfl rfl (LongCert.mono LongQ61.longCert (by decide)) hn B

end PrimeAP.Inst61G

end

/-! Packed node certificates for modulus 61, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst61N
open NodeCert Pilot.Nd61 Pilot.Q61 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 61, XsP, R1P, ThrQ61.P, Th61.tlWf, Th61.thWf, pairs 30⟩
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
theorem C61 : NdG.NdCtx 61 p61 (Cyclic.tab 61) pP ThrQ61.P 10 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p61 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 8) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p61.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p61.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o61.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p61.hs)
    [NdRec1G.RB p61 o61 (Cyclic.tab 61) 0, NdRec1G.RB p61 o61 (Cyclic.tab 61) 1] :=
  NdRec1G.box_of (p := p61) (o := o61) (t := Cyclic.tab 61) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o61).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o61).trans (wa 2))

theorem nodeSound61_r {Kc KA : ℕ}
    (C : NdG.NdCtx 61 p61 (Cyclic.tab 61) pP ThrQ61.P Kc KA)
    (hrec : Recs data p61 o61) :
    BridgeP.NodeSoundP 7908000000000 p61 o61 356 :=
  NodePack.sound data 8 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ61.o1 ThrQ61.o2

end PrimeAP.Inst61N
end

namespace PrimeAP
theorem low61 : LowCert 7908000000000 61 :=
  Inst61G.lowCert61_of (Inst61N.nodeSound61_r Inst61N.C61
    (SplitRec61.hrec61 Inst61N.C61)) ⟨SplitB61.hG61, SplitB61.pos2⟩
end PrimeAP
end

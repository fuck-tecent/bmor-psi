import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Quick
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.NodeTests
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBoxes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N83
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordSeg

section
/-! Threshold checks for q = 83. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.Nd69. -/
namespace PrimeAP.Th83
open Pilot Threshold

def c : Thr.Cst := ⟨19503,538887,79232224976128042557521033489,7108023374764187986054694830080,44144787456000,281474976710656000000000,334,1000000000,82⟩
def s3 : Nat := 1461526616635402184555357421398814050196934191313
def jb : Nat := 1212497
def row : Nat → Block
  | 0 => ⟨0,0,15192,997,160,0x81b6b8d200a281b68288004981b63e4a005a81b630c2001381b61544002481b5ec46003781b5de82001281b57010009381b56242001381b50ecc006f81b4c90a005d81b4bb02001381b49f04002581b49102001381b43c4c007181b411c6003881b3caca005f81b366ce008681b31eca005f81b31042001401b2e506003a81b2c804002681b29c86003a81b26208004e81b244c4002781b23642001481b21904002781b1ecc6003a81b1b1c8004f81b18546003b81b0e15600db81b0d242001481b059d000a181b04a82001481afc1d200b781af93c6003d81af6586003d81af090c007c81aebb4a006781aeabc2001581ae8c84002a81ae7d02001581ae5d84002981ae2e86003f81adc00e009381ad40d000aa81ad00c8005581aca04c008181ac4f4a006c81abed8c008381abdd02001581abbc44002c81ab8b06004281aaf61200c681aac406004381aa9206004381aa5f86004381aa1c48005a81a9c78a007181a9b682001681a9504c008981a8fa4a007281a8e942001781a8c684002e81a7f5d8011781a7e442001781a7c104002f81a78c46004781a6da9400ec81a6810a007881a64b06004881a638c2001881a60286004881a5de44003181a5cc02001881a59546004981a570c4003181a4f00e00ac81a4cb04003181a480c8006381a45b44003281a41088006381a3d806004c81a3b244003281a37986004c81a3078c009881a2bac8006681a2470c009a81a1d28c009c81a197c6004e81a17084003481a15cc2001b81a13584003481a121c2001b81a0be8a008481a046cc009f81a00a860051819ff682001b819fce040035819f7d08006d819f3fc60051819f17040037819f0282001b819ed9440037819e48ce00c1819de08a008a819d235200fd819cce480071819c8e060056819c4dc60055819adbe201ee819a99860058819a8342001e8199fd8c00b28199d0c4003c8199ba42001e81998d44003c81994986005a819932c2001f8198ee86005b8198c0c4003c8198aa02001f8197da5201158197658a009b8196d88c00bd81969146005e8196798200208196320600608195ea0600608195b9c400408195288c00c28194c6c8008281947cc60062819432c600638193b64a00a68193520800868192d3ca00a88192ba8200228191a0160178819152460068819103c6006981909ac8008c81904b46006a818ffb86006a818fc6040047818fab420024818f75840048818e81520145818e2f06006e818e13820025818d890a00b9818d6d020025818ce10a00bb818c8c460070818c70020026818be14a00be818bc4c20027818b6e460073818b3484004d818a858c00b0,0,⟨121621166523698,121621166523851,-152,-53335289,-53335135,154⟩⟩
  | 1 => ⟨0,15192,23644,2179,160,0x81cfec42000c81cfb80c004681cfa684001701cf8c46002381cf7206002381cf6902000c81cf4ec6002381cf3d04001881cf22c6002381cf0846002381ceed86002481cee4c2000c81ce681c00a681ce324c004781ce2942000c81ce1744001881ce0e42000c01cdbd12006d81cdab04001881cd86c8003081cd7484001881cd5008003181cd34c6002481ccfdcc004a81cceb84001881ccd006002581cc98cc004a81cc8f82000c81cc7d04001901cc3c0e005601cc0d8a003e81cc0442000d01cbd58a003e81cbb986002581cbb002000d81cb810a003e81cb22d4007e81cb0646002681caf344001a81caba0c004c81ca9d86002601ca7748003381ca6404001981ca3d88003481ca2a44001981c9e6ce005b81c9d344001981c9ac88003481c97c0a004181c97242000d81c8e91c00b781c8df02000d81c8c186002781c8a3c6002881c89004001a81c84a8e005d81c80ecc005081c7dc8a004381c7b488003581c79646002881c77806002981c7458a004301c72706002981c71cc2000d01c6dfcc005281c6c106002981c6ac84001b81c68dc6002981c664c8003781c645c6002981c63144001c81c5e8ce006081c59590006f81c58b02000e81c57644001c81c556c6002a81c54c42000e81c50d4c005401c4f804001c81c4d886002a81c48e4e006381c47904001d81c44e48003881c418ca004881c40e42000e81c3d88a004881c3b846002b81c3ad42000e81c397c4001d81c36c88003a81c34c06002b81c33644001d81c32b42000e81c31584001d81c2f4c6002c81c2d406002c81c2a808003a81c29204001e81c28702000e81c2500a004a81c2024e006701c1caca004b81c1bf82000e81c1a944001e81c17c88003c81c12290007881c11702000f81c0d34c005b81c0561600a781c03386002d81c02802001081c00586002e81bfee84001e01bfe302001081bfc086002e81bf868a004d81bf1dd2008c01bed78c005e81be850e006e81be6d44001f81be49c6002f81be1a48004081bdd2cc005f81bdaec6003081bd96c4002081bd428e007081bd1e46003181bcfa06003081bcb10c006281bc8c46003081bc73c4002181bc4f06003181bc42c2001081bc2a44002181bc0546003281bbae8e007381bb8946003281bb7084002181bb4b06003281bb3e82001181bb1906003281ba8e5600b881ba81c2001181ba358c006681ba1c04002281b9f586003381b9cf46003301b9c242001181b99bc6003481b98204002281b97502001181b90d90008a81b8d988004681b8bf44002381b8b242001181b84950008c81b81488004781b7ecc6003481b7d244002481b7321800d5,0,⟨91810055060964,91810055061277,-310,-121127760,-121127446,314⟩⟩
  | 2 => ⟨0,23644,29435,3361,160,0x81e0df84001281e0d902000881e0cc04001181e0b886001a81e08b0e003d81e06a8a002b81e06402000981e02912004f81e01586001a01e00844001181e001c2000981dff484001281dfe0c6001a01dfb94c003581dfa586001a81df9ec2000981df770c003581df4f4c003581df3b46001b81deff12005081dedd8a002d81dec986001a81deae88002401de9a86001b81de8d04001281de8642000901de7206001b81de6484001201de20d4005b81ddfeca002d81dde388002481ddcf06001c81ddacca002d81dda602000981dd838a002e81dd7cc2000981dd6806001c81dd45ca002e81dd3ec2000981dd1c4a002e81dd1542000981dcf2ca002e81dcebc2000981dcd706001c81dcb44a002f01dc8a4c003701dc8342000a01dc7544001281dc6046001c01dc4b46001c81dc214c003981dc1a42000981dc0c04001381dbdace004281dbc586001c81dbb744001381dbb042000981db7790004c81db4ccc003981db3746001d81db3002000901db21c4001381db0508002681daef86001d81dab610004d81daa046001d81da9902000981da4996006b81da3386001d81da2c42000981da1686001e81da0086001d81d9f204001381d9eac2000a81d9becc003b81d96dd6006b01d93a0e004581d92406001e81d91504001481d8e88c003b81d8e102000a81d8cac6001e81d8bbc4001481d8b442000a81d89e06001e81d88f04001481d84b52005a81d82d48002881d81e44001401d80008002881d7e946001e81d7c34a003381d7bbc2000a81d7ac84001481d7774e004801d76046001e81d75104001481d74942000b81d70452005c81d6ed46001f81d6ddc4001481d6a7ce004881d6810a003481d67942000a01d66984001581d661c2000a81d60c16007381d5f486001f81d5dd06001f81d5bd88002a01d5a606002081d59644001581d57688002a81d566c4001581d54f06002081d5178e004a81d50784001581d4ff82000b81d4cfcc004081d48f90005581d47786002081d45f46002081d43f08002b81d426c6002181d41684001581d3fe46002101d3ddc8002b81d3c586002181d39cca003681d39482000b81d36b8a003681d33a4c004281d33202000b01d31986002181d30904001681d2f046002181d2e802000b81d2cf06002181d2be84001681d2b642000b81d28cca003881d273c6002181d241cc004381d22048002c81d1c3d6007c81d1bb42000b81d1aa44001681d1a202000c81d19104001681d16f08002d81d12b10005b01d12282000b81d0d5d2006781d0bc06002201d0910a003a81d07706002281d06e82000c81d02950005c81d02082000b81cff50a003a,0,⟨77874182750715,77874182751188,-444,-183153340,-183152866,474⟩⟩
  | 3 => ⟨0,29435,33922,4523,160,0x81ee0744000e81edf806001501edd90c002981edd3c2000781edba0a002281edb4c2000781edaa84000e81eda542000781ed9b04000e81ed8b86001481ed8642000701ed7686001581ed5cca002301ed384e003081ed0952003f81ecef0a002381ecda08001c81eccf84000e81ecbfc6001581ecb006001581ec6b5a005b81ec60c4000e81ec50c6001681ec4b82000781ec2bcc002a81ec2104000e81ec1bc2000781ebebd2004081ebe144000f81ebdbc2000781ebcbc6001501ebb10a002401ebabc2000781eb90ca002481eb80c6001581eb7b42000781eb7084000f81eb6086001501eb5b02000781eb400a002481eb3ac2000881eb3004000e81eb1fc6001681eb0a08001c81eaf9c6001681eae986001681ead946001601ea8cdc006581ea8782000881ea7c84000e81ea560e003381ea3aca002501ea19cc002c81ea1402000781ea0386001681e9f306001601e9e804000f81e9c6cc002c81e9c142000881e9b086001681e98f4c002c01e9738a002681e94c8e003481e94144000f81e93b82000781e93084000f81e8fe12004381e8dc4c002d81e8c5c8001e01e8b4c6001781e8a984000f81e89308001e81e88784000f81e85fce003581e84ec6001701e83dc6001601e80a92004581e7ff04000f81e7ee06001781e7dcc6001781e7cb86001781e7c5c2000781e7a34c002e81e79206001781e78684001081e75292004581e73b88001f81e718cc002e01e6fb8a002781e6ea06001781e6e442000881e6c74a002781e6c142000881e6afc6001781e6a404001081e69286001781e68106001881e657ce003681e64c04001081e64642000881e628ca002781e61706001881e5ff48001f81e5ed86001881e5e1c4001081e5dbc2000881e5b80c002f81e59a4a002881e58886001801e5648c003081e55e82000881e53acc003081e528c6001881e50a8a002801e50482000801e4ce52004881e4b00a002801e48bcc003181e48582000881e47984001081e4550c003181e44ec2000881e43c86001881e43044001181e42a42000881e41e04001081e3d498006201e3ce42000881e3bbc6001901e3af84001181e3844e003981e37804001181e36546001881e35f42000901e352c4001081e3274e003a81e3020c003201e2f584001181e2dc88002181e2c9c6001981e2aa4a002a01e2a402000881e29784001181e28486001981e27e42000881e26b86001a81e25ec4001081e25882000981e22610004381e1ed12004c01e1e682000981e1d9c4001181e1c6c6001981e1ad48002281e17a10004481e166c6001a01e16082000981e1404a002a81e139c2000981e0ec980067,0,⟨69064975525696,69064975526329,-566,-242199146,-242198512,634⟩⟩
  | 4 => ⟨0,33922,37504,5693,160,0x81f87f88001781f87704000b81f87282000681f86a04000b81f83f14003981f8298a001d81f82542000681f80fca001d81f80b82000501f7f18c002381f7e8c4000b81f7e482000601f7ceca001d81f7b08e002881f7a7c4000c01f7a382000681f7894c002381f7738a001d81f76686001181f76202000681f74c4a001d81f74802000681f7320a001d81f72506001201f717c6001181f70a86001281f70642000681f6f906001101f6f044000c81f6d5cc002381f6ae12003581f6938c002481f681c8001781f659d2003581f65104000c81f64386001281f63f02000681f631c6001281f61b8a001e81f61702000681f60e04000b01f5eece002a81f5e5c4000c01f5e142000681f5d3c6001201f5a296004201f59e02000601f59504000c81f59082000681f579ca001e81f567c8001881f55ec4000c81f53612003781f53182000601f51aca001e01f50888001881f4ff84000c81f4f1c6001201f4d1ce002b81f4bb0a001e81f4a8c8001981f491ca001e81f48406001381f47646001281f46886001381f463c2000681f45606001281f43f0a001f81f43146001281f41ec8001981f410c6001201f40784000d81f40302000601f3f9c4000c81f3f502000681f3ddca001f81f3d942000781f3bd4c002501f3b404000c81f3a606001381f39806001281f39342000781f38546001281f37746001381f3600a001f81f335d2003881f32308001a81f31984000c81f30b86001381f2f888001981f2ef04000d81f2ea82000681f2b1d8004c81f29a0a001f01f29542000701f28bc4000c81f27d86001381f26a88001a81f2528a001f81f24dc2000781f2360a002081f222c8001981f2060c002681f1ee0a002081f1e942000781f1d14a002001f1cc42000681f1c2c4000d81f1b446001381f1928e002d81f18406001481f17a44000d81f16bc6001381f15888001a81f12cd2003a81f12304000d01f0f712003b81f0f242000681f0e386001401f0d9c4000d01f0c608001a01f0b746001401f0ad84000d81f09ec6001381f07c8e002e81f05ecc002881f05504000d01f04606001481f0238e002e81f01486001401f005c6001481efecca002181efe7c2000681efcf0a002281efca02000681efbb06001481efb104000d81efa206001481ef9d02000781ef8e06001481ef8404000d81ef660c002981ef56c6001481ef42c8001b81ef3386001481ef2486001481ef0b4a002181eef708001b81eeed04000e01eee7c2000701eece8a002181eea0d2003d81ee9186001581ee8c82000781ee8244000d01ee5e8e003081ee4f46001481ee3fc6001581ee264a002281ee1188001b,0,⟨62995772639979,62995772640772,-676,-297159233,-297158439,794⟩⟩
  | 5 => ⟨0,37504,40505,6841,160,0x82013e10002702013306000e82012806000f82012442000582010e4c001e820106c400098200fbc6000f8200ed0800148200d6cc001d8200cbc6000f0200c444000a8200aa4e00238200a304000a82009f420005820097c4000982008cc6000f8200728e002302006b04000a82005c480014820045cc001e82003a86000f82002f46000f02002446000f82000292002d81fffb04000a01ffef86000f81ffc298003c81ffbec2000581ffb704000a01ffabc6000f81ffa086000f01ff9cc2000501ff89ca001981ff8602000681ff7e84000a81ff7306000f81ff588e002381ff5104000a01ff4d02000581ff41c6001081ff3a04000a81ff2ec6000f81ff1f88001481ff17c4000a01ff0c46001001ff0882000581fef18c001e81fee606001081fede84000a81febc12002e81fea10e002481fe9944000a01fe8dc6000f81fe8246001081fe7e82000581fe72c6000f81fe6746001081fe5f84000a01fe5bc2000581fe484a001a81fe4482000581fe310a001a81fe2d42000581fe2186001081fe19c4000a81fe0a48001581fdfe86000f01fdf6c4000b81fdf302000581fddf8a001a81fdd008001501fdc446000f81fdbc44000b81fdb882000581fdacc6001081fda504000a81fd81d2002f81fd7dc2000581fd7206001001fd5a4c001f81fd4e86001081fd2f10002a81fd2346001081fcffd2002f01fce40e002501fcd806001081fcd004000b01fccc02000581fcac50002a81fca842000681fc8890002a81fc8482000681fc708a001a01fc6088001581fc5884000b81fc5482000501fc4c84000b81fc4086001081fc244e002601fbf816003b81fbe808001581fbdc06001081fbd3c4000b81fbc7c6001081fbb788001681fba34a001b81fb9706001081fb9302000581fb8b04000b81fb6e8e002681fb6246001001fb5606001181fb4e04000b01fb41c6001001fb3d82000581fb294a001c81fb18c8001581faebd6003c81fae7c2000681fadb46001081fac2cc002181fab646001101faaa06001001fa8910002c81fa84c2000681fa704a001b81fa574c002181fa3a4e002781fa3204000b01fa2148001681fa1904000c81fa0848001681f9fbc6001001f9f384000c01f9e706001081f9e2c2000681f9da84000b81f9cdc6001181f9bd08001681f9b086001181f9a406001181f99b84000b81f98f06001181f98ac2000581f975ca001c81f97182000601f96904000b81f9325a004981f92586001181f91d04000b01f91046001181f90c02000601f8ff46001101f8f286001181f8ea04000b81f8d08c002281f8cc42000681f8bf86001181f8b2c6001181f89090002e,0,⟨58398811213555,58398811214508,-778,-349325359,-349324405,954⟩⟩
  | 6 => ⟨0,40505,43148,7979,160,0x820913440008820909c6000d8208ecd200268208e346000d8208cfcc001a0208ccc200040208b2d000230208afc200048208a944000982089c48001182088c0a001582088286000d82087f42000582086bcc00190208584c001a820851c4000982084e82000482084804000982083e46000d82083b02000402082aca00160208174c001a82080d86000d82080a42000582080086000d8207eccc001a8207dc8a00158207cf8800128207c8c400090207c58200048207bf0400090207a80e001e82078dd0002382078406000e82076314002c82075c4400088207590200050207488a0016820745420004820734ca001682073142000582072786000d820716ca00168207138200048206ff8c001b8206f90400090206e50c001a8206d7c800128206d10400090206cdc200058206b31000238206a5c8001282069b86000d82069186000e82068b040009820680c6000d82066ccc001b820662c6000d82065886000e82064b08001282064106000d82063a44000982062cc8001282062604000982061888001282060e86000e8205f39000248205e946000d0205e60200050205dbc6000d8205d50400098205d18200058205cac400090205b68c001b8205b30200048205a20a001782059e820005820583500024820575c80012820564ca001702055a86000e8205428e002082053b8400098205384200048205270a001782051cc6000e82050f080012020508040009020504c200058204fa46000e0204d49600320204c6c800138204bfc400098204b546000e0204a788001282049d46000e8204964400098204818c001c82047e02000582047386000d82046c84000a02046246000e820438580037820434c200058204238a001782041588001382040b06000e02040086000e8203f98400098203cf5800380203c14800138203ba4400098203afc6000f02039a8c001c82039702000482039004000a82038c82000582038584000982036cce002182036584000982035b06000e0203424e002282033786000e82032d06000e820325c400098203224200058203108a001882030d02000502030246000e8202fb0400090202ecc800138202db0a00188202c58c001d8202b74800138202b00400098202a546000f82028c4e002102027a4a001802026f86000f82026108001382025646000e82024b86000f8202394a001882022b080013820223c4000a820220020004020218c4000a8202154200058201ff8c001d8201ed4a00188201e286000f8201c90e00220201abd000268201a106000f82019606000f82019242000402018746000f8201750a001802017182000502015b8c001e,0,⟨54899033571523,54899033572636,-870,-397287224,-397286110,1114⟩⟩
  | 7 => ⟨0,43148,43444,9137,22,0x209eec6000c0209e20800100209dbc400098209d88200048209bf5000228209bc0200048209a90c001982099f86000d02098fca001582098c82000482098306000d82097c8400098209698c001982096006000d02095cc2000482095346000d02094cc4000802094982000582094006000c820939c4000982093006000d820919ce001e,0,⟨51876835706328,51876835707601,-962,-446037023,-446035749,1274⟩⟩
  | _ => blank
def sp (i : Nat) := readBlock 43443 19503 jb (row i)
def sg (i : Nat) := (row i).g
def sA (i : Nat) := (row i).start
def sB (i : Nat) := (row i).stop
def pagesAll := (List.range 8).flatMap sp
def logs : List Nat := log25 154 0xc51680626da0312ba01890300c4634061fc5030f29818737c0c37cc0619f0030bbb81855e00c28ec060f5e03072a81837400c198c0609190304048181e000c0cde0602a602fff4817fd700bfc8005fdb102fd72017e9500bedd405f40702f7f6817baf40bd8b205eb2502f4a98179b840bcb4a05e3c802f0f38177d800bb85805d99402eb260174e880ba33c05d04302e6138172dd40b92bc05c74202e2eb81714840b831205bd2602de34016ebb00b715805b66702dad2016cd5c0b620805ad1602d559816a7980b4ef205a50602d07101679740b2d420595c102c83701636e00b17ca05883302c32a8160a300af97e057ac802bce5015df340ae7860570b002b74e815ade00ad4d205650c02b1fa81579c00ab3d80557a202a97d8153db40a9a0e05496102a2d6015028c0a7992053a2e029c6f014c8bc0a5c280524330290a60147f540a39c005123502852281422980a0abe05005e027f56013e61409e87c04eed80272c68138e9809bbac04d9e1026bf00134f40098e5604b9c9025bbd012cb280960d204a41e0250ca0126724092370048c2e0241cd811ead008ef4e0467c702323b81168e808a64804387202181b010afe808468a041eca020ac6810078407cd4803d49601e71e80f03f007571603a3ec01c5b480dbfd006b740000000 ++
  (List.range 8).flatMap fun i => logsIn (row i)
def raw (i : Nat) := Threshold.assemble c 43444 (sp i)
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
noncomputable def b6 : Nat := (candidate : (by
  refine proposal (raw 6) ?v ?h
  case h => conv => rhs; whnf))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
noncomputable def b7 : Nat := (candidate : (by
  refine proposal (raw 7) ?v ?h
  case h => conv => rhs; whnf))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
noncomputable def w0 : {v : Nat // v = glue 43444 0 0 [(b0,0),(b1,15192),(b2,23644),(b3,29435),(b4,33922),(b5,37504),(b6,40505),(b7,43148)]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def word : Nat → Nat
  | 0 => w0.val
  | _ => 0
noncomputable def tlWf (i : Nat) := low 43444 (word i)
noncomputable def thWf (i : Nat) := high 43444 (word i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem walkOk : Thr.walk 23863869419756716350 s3 19503 jb pagesAll 0 Thr.regEmpty 0 Thr.regEmpty logs = true := by
  decide +kernel
theorem jbOk : Thr.pin s3 1000000000 jb = true := by decide +kernel
noncomputable def test (i : Nat) := Thr.groupOk c 43443 (tlWf (sg i)) (thWf (sg i))
  (if sg i + 1 < 1 then 43444 * sg i else 43443+1-43444) (sA i) (sB i) (sp i)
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chk6 : test 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chk7 : test 7 = true := by decide +kernel
end PrimeAP.Th83

noncomputable section
namespace PrimeAP.ThrQ83
open CutSound.PagesQ9 PrimeAP.Th83

def P : Plan := ⟨19503,538887,43443,43444,1⟩
def seed128 : Nat := 340299815061784323493049037670312151342
theorem unit128 : EdgeG.Covers 128 19503 1 (EdgeG.unit seed128) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem o1 : PrimeAP.PagesQ9.O1 9276000000000 P :=
  PagesSched.nodes_of_ends (v0 := 999958734177) (vN := 9276294749009) unit128 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem chks : ∀ k < 8, Pilot.Thr.groupOk c P.N (tlWf (sg k)) (thWf (sg k))
    (gBase P (sg k)) (sA k) (sB k) (sp k) = true := by
  intro k hk
  interval_cases k
  · exact chk0
  · exact chk1
  · exact chk2
  · exact chk3
  · exact chk4
  · exact chk5
  · exact chk6
  · exact chk7
theorem topOk : EdgeG.edgeOk 128 seed128 586426 11444178420033 = true := by decide +kernel
theorem htop : CutSound.Edge.ideal c.R (c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound unit128 (by norm_num) topOk
  show CutSound.Edge.ideal 19503 586426 < 2^48
  rw [← h]
  norm_num
theorem hs3 : CutSound.Edge.Covers (3 * c.R) 1 (CutSound.Edge.unit s3) :=
  ThrGen.covers160 (p := CutSound.Edge.unit s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * c.R) (n := 12) (s := s3) (by decide)
      (by norm_num) (by decide +kernel))
theorem hf : c.f = Node.fac 83 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem o2 : PagesIfaceQ.O2q 83 P 334 tlWf thWf :=
  ThrGen.o2_gen 83 P c 334 tlWf thWf 8 sg sA sB sp pagesAll s3 jb logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 jbOk walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 8) (F := sp)) chks
end PrimeAP.ThrQ83
end
end

section
/-! Final interval checks for the cyclic group modulo 83. The packed
arithmetic and node predicate build on wanyank, Task6e0f1bf5168b5b9e6f14218d
(Apache-2.0), with two real channels and explicit data for this modulus. -/
/-! Prime 83 at mesh 19503. Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). -/
section
open CutSound
namespace PrimeAP.Glue83

theorem cover : Edge.Covers 58509 1 (Edge.unit Pilot.Q83.seed) :=
  SegCert.cover (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem TC : PWordG.TabCtx 83 (Cyclic.tab 83) SegCert.pm (SegCert.ck 83) Pilot.Q83.cfg :=
  SegCert.tableOfPerm (by decide +kernel) (by decide +kernel)

theorem WC : PWordG.WinCtx 19503 1400040 1000000000 73354 330812 202652 2 2 220064 1212498 :=
  SegCert.window 1000007506 cover (by decide +kernel)

set_option maxRecDepth 65536 in
theorem perm : ((List.range (Cyclic.tab 83).nc).map
    (fun x => S1DigQ.rowI 83 ((Cyclic.tab 83).res.getD x 0))).Perm Pilot.Q83.us := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem check : SegCert.segCheck 83 Pilot.Q83.seed 1000000001 73354 27 220064 1212498 330812 20
    Pilot.Q83.us Pilot.Q83.cfg Pilot.S83.s83 (Pilot.WordsP.hsOf Pilot.Q83.rs) (Pilot.Q83.rs.map Prod.snd) = true := by
  decide +kernel

theorem FC : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q83.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 83 58509 1000000001 73354 220064 1212498 330812 20
    Pilot.Q83.cfg Pilot.S83.s83 (Pilot.WordsP.hsOf Pilot.Q83.rs) Pilot.S83.l83 :=
  (SegCert.contexts (lw := 2337) (Pilot.Q83.rs.map Prod.snd) cover Pilot.S83.ok83 check rfl).1

theorem T : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q83.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 83 58509 1000000001 27 Pilot.Q83.cfg Pilot.Q83.us Pilot.S83.s83 :=
  (SegCert.contexts (lw := 2337) (Pilot.Q83.rs.map Prod.snd) cover Pilot.S83.ok83 check rfl).2

end PrimeAP.Glue83
end

namespace PrimeAP.SplitB83
open Pilot.Nd83

theorem hG83 : Pilot.ChainH.cstU 41 30 435625 362272 288919 215567 142213 68861 (fun cu =>
    Pilot.CheckP.bodyGT 41 30 25 81 30 435624 362270 288916 215563 142208 68855 cu
      (Pilot.Q83.wr 1) (Pilot.Q83.wr 0) (fun ok _ => ok)) = true := by
  exact SplitRecCB.gSplitF xGL2.property xGL3.property xGL4.property xGL5.property xGL67.property
    kGL2 kGL3 kGL4 kGL5 kGL67 kTk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pos2 : (Pilot.Q83.wr 2).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 xR1L2.property kR1L2 (by decide)
  have h3 := SplitGX.okR3 xR1L3.property kR1L3 (by decide)
  have h5 := SplitGX.okR5 xR1L5.property kR1L5 (by decide)
  exact SplitGX.rPos4 h2 h3 h5

end PrimeAP.SplitB83

namespace PrimeAP.SplitRec83
open Pilot.Nd83

theorem plan : SplitRec.Plan Pilot.Check95.p83 pP 41 43449 2460 2214 30 27 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide), (by decide), rfl⟩

theorem recG : SplitRec.six 2460 41 30 43449 pP.cs
    (SplitRecC2.obGs 41 30 25 362272 81 30 435624 362270 288916 215563 142208 68855 435625 288919 215567 142213 68861 (Pilot.Q83.wr 1) (Pilot.Q83.wr 0))
    xGL2x.val xGL3.val (Pilot.CheckP.fldAt 0 106895036 xGL4.val) (Pilot.CheckP.fldAt 0 106895036 xGL5.val)
    xGL67.val := by
  intro htop
  have H := SplitRecC2.recGF (CS6 := pP.cs) xGL2.property xGL2x.property xGL3.property xGL4.property
    xGL5.property xGL67.property kGL2 kGL2x kGL3 kGL4 kGL5 kGL67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem recR : SplitRec.six 2214 41 27 43449 pP.cs
    (SplitRecC2.obRt 1 41 27 435625 362272 288919 215567 142213 68861 true false true (Pilot.Q83.wr 2))
    xR1L2x.val xR1L3.val (Pilot.CheckP.fldAt 0 96206582 xR1L4.val) (Pilot.CheckP.fldAt 0 96206582 xR1L5.val)
    xR1L67.val := by
  intro htop
  have H := SplitRecC2.recRF (CS6 := pP.cs) xR1L2.property xR1L2x.property xR1L3.property xR1L4.property
    xR1L5.property xR1L67.property kR1L2 kR1L2x kR1L3 kR1L4 kR1L5 kR1L67
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl htop
  exact H

theorem hrec83 {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 83 Pilot.Check95.p83 (Cyclic.tab 83) pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP Pilot.Check95.p83 (Pilot.Check95.p83.outs Pilot.Q83.o83) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < (Cyclic.tab 83).J,
        NdG.RecP Pilot.Check95.p83 Pilot.Q83.o83 pP XsP k j := by
  refine SplitRec.hrec C plan (A := (Pilot.Q83.wr 1).A) (B := (Pilot.Q83.wr 2).A)
    rfl rfl recG recR ?_
  unfold XsP
  rw [xGrL2x.property, xGrL3.property, xGrL4.property, xGrL5.property, xGrL67.property,
    xR1L4v.property, xR1L5v.property]

end PrimeAP.SplitRec83

noncomputable section
open CutSound

namespace PrimeAP.Inst83G

def D83 : CutSound.PDesc.PDesc :=
  ⟨19503, 1400040, 73354, 330812, 202652, 2, 2, 220064, 1212498, 41, 30, 9, 27, 9, 27, 81, 25, 2337,
   435625, 362272, 288919, 215567, 142213, 68861, 435624, 362270, 288916, 215563, 142208, 68855, 2214, 2460⟩

abbrev Box83 := WordPair.Box D83 Pilot.Q83.o83

theorem layout83 : WordPair.Layout 83 D83 Pilot.Check95.p83 Pilot.Q83.o83
    true false true true false true Pilot.Fw83.f0.val Pilot.Fw83.f1.val Pilot.Fw83.fT.val where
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

theorem inputs83 : WordPair.Inputs D83 Pilot.Q83.cfg 20
    (Pilot.WordsP.hsOf Pilot.Q83.rs) Pilot.S83.l83 1230
    Pilot.Fw83.f0.val Pilot.Fw83.f1.val Pilot.Fw83.fT.val where
  len := by decide +kernel
  cfg0 := by decide +kernel
  cfg1 := by decide +kernel
  nonneg := by decide +kernel
  off := by decide +kernel
  total := by decide +kernel
  hF0 := Pilot.Fw83.f0.property
  hF1 := Pilot.Fw83.f1.property
  hFT := Pilot.Fw83.fT.property

theorem lowCert83_of (hn : PrimeAP.BridgeP.NodeSoundP 9276000000000 Pilot.Check95.p83 Pilot.Q83.o83 334)
    (B : Box83) : PrimeAP.LowCert 9276000000000 83 :=
  WordPair.lowCert layout83 inputs83 Glue83.WC Glue83.TC Glue83.FC Glue83.T Glue83.perm
    rfl rfl (LongCert.mono LongQ83.longCert (by decide)) hn B

end PrimeAP.Inst83G

end

/-! Packed node certificates for modulus 83, adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d K17 and K26 (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Inst83N
open NodeCert Pilot.Nd83 Pilot.Q83 Pilot.Check95

def data : Input := ⟨pP, Cyclic.tab 83, XsP, R1P, ThrQ83.P, Th83.tlWf, Th83.thWf, pairs 41⟩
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
theorem C83 : NdG.NdCtx 83 p83 (Cyclic.tab 83) pP ThrQ83.P 14 1 := by
  constructor
  case ht => rfl
  case hlenK => intro k h2 h7; interval_cases k <;> rfl
  all_goals decide +kernel

theorem sl : Slots data p83 := by unfold Slots; decide +kernel
theorem cv : Covered (NodePack.metaRows data 11) := by unfold Covered; decide +kernel
theorem oA0 (o : List Pilot.Check95.WR) :
    ((p83.outs o).getD 0 []).getD 0 0 = (o.getD 1 wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((p83.outs o).getD 1 []).getD 0 0 = (o.getD 2 wz).A := rfl
theorem wa (i : ℕ) : (o83.getD i wz).A = (wr i).A := rfl
theorem box : R1P.getD 0 0 = Pilot.NodesU.catW (256 * p83.hs)
    [NdRec1G.RB p83 o83 (Cyclic.tab 83) 0, NdRec1G.RB p83 o83 (Cyclic.tab 83) 1] :=
  NdRec1G.box_of (p := p83) (o := o83) (t := Cyclic.tab 83) (R1s := R1P)
    (i := 0) (j1 := 0) (j2 := 1) x1a.property (List.getD_cons_zero (x:=x1a.val) (xs:=[]) (d:=0)) rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 o83).trans (wa 1))
    rfl rfl (by decide +kernel) rfl ((oA1 o83).trans (wa 2))

theorem nodeSound83_r {Kc KA : ℕ}
    (C : NdG.NdCtx 83 p83 (Cyclic.tab 83) pP ThrQ83.P Kc KA)
    (hrec : Recs data p83 o83) :
    BridgeP.NodeSoundP 9276000000000 p83 o83 334 :=
  NodePack.sound data 11 C hrec
    (NodeCert.first data C (by decide) rfl rfl rfl rfl box)
    ran sl cv ThrQ83.o1 ThrQ83.o2

end PrimeAP.Inst83N
end

namespace PrimeAP
theorem low83 : LowCert 9276000000000 83 :=
  Inst83G.lowCert83_of (Inst83N.nodeSound83_r Inst83N.C83
    (SplitRec83.hrec83 Inst83N.C83)) ⟨SplitB83.hG83, SplitB83.pos2⟩
end PrimeAP
end

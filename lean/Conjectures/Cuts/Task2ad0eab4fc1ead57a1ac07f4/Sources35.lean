import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources103
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources106
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources107
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources108
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources109
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources11
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources115
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources120
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources124
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources126
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources17
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources19
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources25
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources26
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources28
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis11Certificate : PLift (∀ i j : Fin 20, expression 11 i.val j.val = coefficient 11 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis11 : ∀ i j : Fin 20, expression 11 i.val j.val = coefficient 11 i.val j.val := basis11Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C4P256D4Details
end SourceFineClass15C4P256D4Details
open SourceFineClass15C4P256D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C4P256D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 256 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P256 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P257 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P258 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P259 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P260 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P261 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P262 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P263 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P264 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P265 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P266 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P267 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P268 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P269 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P270 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P271 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C4P256D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 256 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C4P48D4Details
end SourceFineClass15C4P48D4Details
open SourceFineClass15C4P48D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C4P48D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 48 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P48 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P49 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P50 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P51 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P52 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P53 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P54 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P55 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P56 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P57 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P58 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P59 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P60 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P61 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P62 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P63 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C4P48D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 48 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock9P0S0G1Details
end SourceIntervalBlock9P0S0G1Details
open SourceIntervalBlock9P0S0G1Details

private noncomputable def SourceIntervalBlock9P0S0G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 262132) :=
  regionSpec9.evaluateLocal 0 0 u regionGeometry9P0S0 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G1False : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock9P0S0G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock9P0S0G1True : TargetPiece regionSpec9.width (regionSpec9.cell 0 0 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic51.Packed
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputPart0 : ℕ → ℤ
  | 0 => 0x1
  | 1 => 0x4ce192bcd44fe1ddcce1c84d57079c5ebd207be0419507a18ee477920883cc002f76d2945b5683d4b810283d42c8056d0030acd4837089cc74e0ecace24adfd035e1ea624f645ca7d3a3a9d076ef64f8aa802e12ae72539d49d822a0970e7d5aa52dd5bb4d55ac93007019e4ee0b503d5bd98d30fa4e40f6e7c0fd1fc4d1ac7f08453cda48f2a4ab88d385670c562b198414a9ac251b90fd416cdb73d64a032a1a93ca849e3660998e8d092502e598e45db3bd410cf48f9080a914c792111837d0889e2d339910daaabdbcb7da00fd84c1e642970ff292824411782079c1bed5a82c20c7eaba606e962210995803a562a027ca8231c13b7957a685e3a6cd06305f0a999926c0ea6e47578ea0d2e1d656bf7cffb7f862d26fff45184b85e2d0f4596865dfdd12edf85ddf8894f1fc94087b7c04727e75df92af3326b57827d86e0003cdd5b27ad75d1e22a275a63a28c5e17bff5bff451880f413acb3cf661b40614db644a07fd09834f4c5d717433d87546bf91e9c40b709b7d5a72df6fd9e738310dfbfd1eb31c8d223461e71e844842c68f8b81b53ad509fa6ee067001a24d53bc93c8a0fd57a5ac7bef4e424897d0b65cd42a430cdd35ea7b0e78bf449e8a070242fbc2a4c7044c46d45cb0393fb165bc3174bc491adcad660eec8c0e4432b09e228e615
  | 2 => 0x2c37f64568ffdc50397db1a76efa29f1cbb57bbab720ec53e90e35d00579d1fd44b132d70cc24e7ee8eb192833661facb59df4df7f939c19f55822763ae63b362f49c32ff7a58d9cda3603c0b54b371469f97fb1359e1efdd108a9984f928a727afbb6482499c7d6f20576599d7209968ec603bbcedc4a4283ffe4fdd5c532a683d3d0c5e5a76aab34e93a43e42e1296a3c8ec0cee318bde2a28f8e837b5d9040584c8b11888d9d60ef92ddad050b4f34e2d58fbb926826ad3cecc77edeea507a51e75efff5c5f7786ca8f24189deac3985b0a6e3171d28d6b75e905b209a3470ec9e6a34ccc172a753330335e1d445a0a588a096a761a49fafd560f9536ed65e689748a21db70afb50631ffaffa33255f559267389db9aabf90c85c40c21080c190c69835c62609cbdaf91f8780d4ae216fa4e6288089c757dd6ddba8f4b3fba1778674dd24b2864133d1b560654f763fec50580c9707e265dd3dddd59d1cad92345b1ae8f9f9bab2b37cca5356cada0127a79aadcc9eb4e57e8bd9a66b7e0281b073f586f3abcb310a9a9c4d71a4c8978d22219020693cf4c0b9303e50f6cbd6255bd2ee7cee7762890c1d4877a80c38c0b678b71318ed49a13de47400671e12a80093c59a1db826674d364c9688cb374f8341804e8cb5ebd41618c20ea7de82eae7467da
  | 3 => 0x3b82427d4bae8c8a6f419ff684ed248b8a4f43b2f21a73c33b80544ae08dd9bcd89e37ac60c0acedd00bcfeb85a32ea18f361fdd49725569daa28a7880318c3df1617bcbe13d28b7637ab93d661dbe61706ada98c24e1d474a5a3ecfa76d2b9189e790806716e43263e6f58ff07f00a57d6a6f170d024849831d0cb9583c238e4b23d7d33dc75f1e15dc67d62a177955042ecb8caf823a439382238e244e60b32049b54441050623f48a1b951b665c8aa736d72352b8dd6394f12f7f4e7106bae26d5dd634a9c54f64ee9716fd35f527932cecbb362e98187f960e5a81747058459a09cf6636a0cb9033e25c3e04dfb42d38f28ab54353ff790dc63f2d5c964a05729d42168f8d9c1a985862207adedd985742156053b0e889ee97dc219b8de3dc1441069d5e94d02edb3d992534bc57a2f86252b9fd06100d82fcfc7df214ca3fd9dae679b516391c4168a4d2190693e1b01d90148b2032506e139c0b889c36a01eec76c88dcf3568bfb0c00b6620c65a5baad689c6d93bac0eca96c1a7285b2b0135f4566461b32bca65441c175191685bff48ad9e2e4433fefaad7a682c0c57683bfa6e605058a12e07b080f16130b62faad697d5c3dc73015047785bd71675749cefa5d415fdf603b3a04b47d47ff61528988cea9128b2bc8970db62c973f21a8384cec
  | 4 => 0x2356172391934ca4badf9cec510b0c1e332db7b27111d3c7160ca302ec427af68e93014861dd349b1bb7233268320f1b47bb39a6d39af32b0e041b416924088cdc73ff029c143387a722cd0b096c9d721f386563fec070fa33f646a81146c855176862443ee3d60a0163a3af00d117950b35db41072c31c612d0cbd73fc4729cc2d325a356c6043272805432c0bd2cd6d282d9cea73dafbcedd30498a0e0a37318bdda6e90fd2d4edf524902b7f5794a36172d80ac78a4fed2059df8ae6b9212c3b17698a6bf43d3c110341a52892352da059b1fadf0d71c96ca1100529b58103e859abf14d7e8df70b7906f587c48c9834c092de93729f4b20ea0844205b28f6775ee8a0b9d56802a3269457e102151debc88cb22b234a350fd19cbb8469860222e6d35ac4216724c75f8c038f1677ac0e3f23c1b0a3b22af63e026a6b5d3d3d5372141291670ef04df261b1cc49983987f3647bf1b234788ecd23feb8732a8384e7b2295c6d869fc6352092cd7fe7465238d23333256f8928180a075c7d7312ce04683e4b04400cbf12621df0262aa1b2d83c6019e6733336e103ba095e4ae3459bd6088f951b0d285ec7441c21df03d9042eb52dbb011fa2d70f48d9f139c5576dd57a57eb251b13f05532ca7dfcfe2e026e5fc9c313b1e090e4b6a0c4cfb0095bd18c2d
  | 5 => 0x5cd9b0d039150eb454ec5a4f317d1b79bcb3c3e158ee8f7dbfe7994a9629591eecfafd299db64c6ca872bfaa8f2b93fc1f1ce08a9ad0e44f60a887de126df5d28f091b0b166c198eb0ba641fbbe5a1404c915747f8ed97d18a76cb569238f27c8a111296eca846f04fc21b74a07a2c3896745098bf16f00df215cf0fdd30b58d5277e0ff8f135ba502869675b99580e7d93e68f2538524d83b9237079fc730760dca76b17db09dbb477716a828478910ddee67646b35531a383877c259392a6ec4e51bfb9b389820a94e6205a45afa8efbbe5310a0f115a3a3d12514f2cad3a5471b38e5d5fc890e06d45c4cba0a9e30f23efb97a2d8291e8b4ecfd2a072481d30bf1a25b16e23d06e98fc2295b8e8bde26b1213341a86f50f9669e3c20baa5b11b8f34412e0822973dd8959bce7af10205ae9c4d6c6a2073e0e4a15fb40163eb5a413c7154f5adcb0479185458204f3d06b82f33ee92819c7e6eaf3b5f1a5d002ebb649b51b81f948412e5e793818f2939e823a249b5bec46a15e83de828a67ea31150d152ea3859732857004e717a13a4c48df86202c6578a02c24fd20d35576417437cac8aad0c1096a7af58f1da0e902b1d27dba41a7bdc5d4244f7301486ae71c4689a5e71f0497e47a0c7c85aaaed14b66a419fa94277e1faa6d607706aaf0b3b631a
  | 6 => 0x1ff3356b3830f258e618a3d45731caeb3cc9e5f5d956c600eb2bd0aab46f11a76b5b2b07c224e68631bde6a4f1af0299eed070a99d00c2527734386d64c6c788a4bc1794fc10a772cd2c092cf24a20f64dd7880d449c8340927f13f23614d9c928436e8dafe5f4e1d898fc4c0f9ba20381fadd1b418c501368dd1f678f894db4bc179abd9aca214a351b1f4590c8f719f11d416a0f620bf54aa19310b188c6b69a2f23b507c4fa0a72afce562f28d6fbe46afc4189abcb33bde90839352209f772433388bca49fc8b87b51239cd36c0e334c16b20b15423e6597f871af6d47c60b1facd9c65aa695ab9eba965373024d273d95ea6942c76bd9432fe74729991357ace52724ffa6e8258a802e9b6238e804feee10d55b39d7d04de1a37e9aa18394462b96f987218b6092c00fe725f267f18380b727e341f0e05d8339f03762adcf4ffa722052e6881b9b9003264f2a82b5165a14bbb7ba52610903d29ee9b8f5347a8efbbc91b1581067e48b3af5681b921191509af9706047171344a0588a6125382cafa026f0e9cd3b1b660a97379bfd417800592133728f270345359bd7fb681c7d892cfc09ab6046ed4e68cff07dbaca46dad457e91c1b74f6fca924cac4b258066ae6a4d49a4a78a16cca49e3b86c86fd0326824eb00dc4ffa72ee57123ffcbaa53a06
  | 7 => 0x33a15ec089158d0ccf98d97075881bb591c15425f0b58dc31588252b257a28db744a5b8806418a749db8506c44b15a22831b3c4ad3eeef295678f0a638d1c3667c221435270156bc07e62cfa159c63f3a25bd9508474401eff1fb4517e630670f9f8392fb2d703299d019c21ccff0f92ee24290869d001b0d3500e5759891732910635085680e669e530cfed4a5354feb082a0bb33031c72a1f8da54b95bb36271173ed45ab98c6320259034b42d47c19fbbb82aa055bef2d3792db7f287e8e22f3132128491d49cdda0cbac24d3e7333d02e1b810b565381e5ccc26a6da1b7be8842596e870e6fc1a784907c6beb6a155d6765a53391ca0c86aa2a8f5f23e5e3d26ede038133e189cf00a2296636257ea1af35273f10b38b2564b01eef11bbec2002b428e346a9e1eea5521082cbc754c35afa09dcf001e4856c2b218c6edce93f362e6c4e495532fe8ef37fdd426f8c024b38ce4b5c6724c114d83f8758252b79c526524578659204aa96d7eb31ce7e027f8d111798e55ee4c0e98835fe405db6bcb52abf9699a8b0a6b2b8f075590f2ddb9eabadee64e52dccf4b647499dfdc769b159bb420d5645adb322e850f385acb8dcf4ca55e4bb77e397365d9b63180bab06d7122c9ef27448b3b05a51f3b0cb399fd150edbb89547be15e3a08c94841771f088b
  | _ => 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic51.Packed
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic51.Packed
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputPart3 : ℕ → ℤ
  | 0 => 0x445a9ccdedd182c5435cd40cd3d2269451263a614f57cd3f44c7e9fe57c6d09871b540c6e4501443c09e38012d9173b4ff2e4ac53f340c734dba6e97486997d4597af127588f7a4cff337f3c67ed392132edfd3c74610d5f63ec7a51f5476cc65a3c5537f8f2c1150df67b28605919432c1465565344d636e6935d7ddec9b39ba58010678e9116232aa4ee46a6271d981f616b6f15367f6b87d5f2726c58e82c5d3b7fffc410574d9a8abbbc6344a988f741a280c76a9d48bcea8da427a2aea78ca21eceef45ca9c3b2f413f63f388ea9ef7d98ab94552a1a0e46a8a3e9d4ad61dd4f7dba313995f3873eaf6f4d9e6411afe68583ad89943039123783833f40a220198a41ad0ebdf3c40a69050b9ceeaf842601186d5acd1178bb09fb9e4de4034348a6792fa2392387068fde680a367b5e31951ec0376b23ac61c43f4f3854956122a8c9f2867a7de2cc2d93df16676b563ed4b2754a99b57d2aaf47d48cb51640f40b1a16bf6643f2c8beef4125950f3afa12ee2c429031c1822cb3e18e13880743ac4840bad43d05634adfc924903d67ce59961af39919289a3d9663cf60c3504216669e7f0415db4dcc46cc10b0860694b079f0e690341335c4762c363b91e38e22c0e0f557a7caae74ca3c64b8ff1465a085e57373fc8122e4ba2e3d357ab3fbec0c83
  | 1 => 0x84d209bb5910cc5ec42f62d025541621933d51ea698f608853346ae2fd947589b4a53c43dadcd34fafeb2e7a1c41def6c2273e77b125a74fee2fcc0c7f39e9c50812096031426ae793ad4f03fe6231806bd4ada14d931d2f79a3d448dced30b8369756ae20c9fb35549276d6c5a267c3751ff91a93fe132dd4129061ce60a9abc22aecea26887a159c47649e6724ffa5afd759744b649c1e64f207de985d3c6e67653817b39a2929b3d60fc4ebc8e2f9c49d0d3ec04f0cb7ff08286acb7a1f119fde200e17f7551cb47cbd057f2afa8303b54540c099f0d8363d49e1071aca5320d79424dcc42d1c087299d6ede55478abeb42de8add0304b3f2e145be632704224ba03ecfd15d3386aea8c136dcde7329f36e9dc16dadabdfe7f1d741f1d90830a1499ebeecf0553fb8747225be64567b4a06d05cfd11d5bc9129ebb734381c8ba86d0caf4c4addb94fc8065129a5188db48d4e32f5a14e5f89fe04d703348dd0cbbea341e0d0815f2681367fd2f76cebca0cdbf2af3e234e62125ccffa1e4ef4f16e87d0661c361f929a85234e4bec95f43191fc7ebf656a590cf7fae2cf054acd9a5ae2687d83687647be8a6a9225c93c87f2cce1a09d328ef13079da3d2e1ba9bca00e8f932aa08783163f9ea709d83c4a1a6e49950ccfe76c26c1d80ffaf14cdc2742
  | 2 => 0x15b94b2040b22b8134637dc5212e33cae92c2045d8322f06f65cd8f7238645f0ea549e5ea448157055ca738a3c686c738242ef0cebc75a1da066fd259fbc6d6b1c4e873a19d5f9ca1f3c578c2b54a4022b93100e3d805564414a9bd7f8e83dd4f96e10183ccdc60e563d8eaa59ff4df53557088d148e4c924dc627623c9863cdc32bd0183002aff05c4593bb3106ed5f077436726835f57ba8a3ae77e6b5f609ef662dfe24410b2392f77ec766dccc79e790daccd0b9c18c90e38654e026faf85a34be273a6be527ae9158e59dbb3a873269b5ceb22536b12b38bf312df03c76d4ca9adc5bd2c98238e466c21d1f9c7933463b10143bf03bf592bd50b8b92bf99e7585299b11ecc885074b0bbeda54aa89f5964ea9c1e29c0bba88b8ab8b738c7a1de18ea307cdf339d38d27397b60f9a50373fc5306bc73f8a76b927cf8ba13b1402c8a7c9d9fdd2a6fb0bedf8423d1d9702c49d130ff77adfeb775238e9eb8d70cb71e4ab77c6fa7235c75edb1f4134c826b9b6462d35cb8a7c9aea192695c4c5227d20e624ad64adcecd572e0807c8a40c052187354d7a22bfec84f68fd7cab3206beca3707391f1ddeba1bf3819d4b7864b3988a7cd841386fd17d6109be28c1af61247e7c898ae8478ce59c96367f7e39b6ce6caba856f98af18a63ae28b0507d4f34c
  | 3 => 0x6617efce4380625d6afb55d2bc2f7d45d50534a8c9bf715c520320b228a262473ea73676fd0d11460c87cf02d5e1eb646c36ee78d7ba02042bc89a3a94c7821aca119352690d2b18fbc8947d7a35908fe897c30204e106eeeae73650066e9fbf49f8578ac6586d3e2011940f057f5511196f231b2251c458d397d470a5c1002be6f2749e660c255f0c28846742e695bfc1662d8b6910c096a4f698cee2c95adb56668a43aa523793e0f220e55021d60ea16c6bc3cdfab1cffd97a1e1da5d103859d9e52fc3f782867d885219941555d42cb50edec21f978989cf32e50a9ac7a60b494fee00051a77d5ca7a838e202e0414c0fd71e57d2b2d376145fb4caa8cdc2444d59910f575c53ffef8386a3f752d96200fb5a1a854d54e121cba5564bc2039dff4e86e394668aa1dec479fd9d8e28a6f0332f11791d16f7e88bee5ceefb0dbba6a69774fe8bdfe499182a9ca2de799b1530e14cc88d471e741583c12a3ce662b82173d94f503110b9fbcb7c2d7972aa5e5714673f048407b9b97c70b4fa84bdab8032814ef46d21e82dbe9832d1e9f9423b48b57a2c093d1ac85cb5017d7a03346525c45746ee453bb07f35749b21856ff3ae86284e96f6e7defc99ca88f1eeee7d122f93f290e50e239d8e7d8f6775adf948fe414e9ee4fac25d788e124d1f001a72a7
  | 4 => 0x5382696c4eafb08902f38f8c4e2ef9ed504b9f4e47229e01aeb7c899399d6919cee6b6ce159ccea9044cfd1b3b324061a3e5072c158e3d4011ea4e56a19871ced077ef460d0624839165397b2bb697462ae76345579d644b01f932b62745f5efb0d29c4c5b0557c83e98e5c06e7e6986aa4d9d5a2e031b4585820bb9668dda5e6c324b7a6944d72a7e47682d3b28dd42d53c74e2c847d3aa64bcf6122810d4612d9982c7bc2321db33bb87a81032a3973df65cc2c9dd7194a499d7e61b6357d941c7a816903f8494d4005c406fcc562ad8aba902d9833afc172a1110880593073046c3c112c6ca6b0f180d9f450915ece0e3fadbb6b3753114fc98e401c5006e29e369551b73e6a550051cb137c3b394dd0870bb1b0931f80216d7a1932e21464ff6b8f953d4b29a3bbb80e49c6d599ac25fc4828fb6398e28416d25ebf5c5a3ac6bcc681e19b4cefe06f69d1fa5abdd0e4b8ced99f9e2aa214aa9610c06dc83f2fea0d70b7afdad08d070b8edd59b03ce76cea785e430af2717c7bc16e81fbe85c4701118fb4165e0424aad144fdf7abfad5f3b44fb36206412a57af6e8a3cbb81ebfca7cb4422733a20d9bc69917973dc7bb2eb51638b2a8d48a59cd629fc29bbdc33d5774f350ed10f13e8c3046141370100d3fd6bc03378a49973986e5e07682d723817
  | 5 => 0x4538b21589ea62b2fe8b1fd3a7ff8a932b1b23895ab8b8fb31b51cd151ecb9e7de4da2c3f88791800fd795aebf3810839469ba239f1f09174637ef7d91ed2d584f5371c3741e1886a0ca4124715ef858712f67e31b7e1804fac68e991e82fbf5b73e9f538fca85b16ff1e2c4183bdab7cb55547da47ff413390bbf8093ae34501d645d4b0e38d089cf7990edaaa73354123096d6341a55cb9d2cb032139e5d0e3e8de22df708fcb38c0d2e5a2b37f9aeff72b8f1caec54931ce634a709c89749635b001fd0b28aa1e59c92ea54a655e5595f32e6d8d34482d8ea1aaaf57274e4659b5791a77148a61b432a96f8a53480876d71c03096389befd785f737135878c8a71ab6ee97050909cfaa6eb9886a0a64eed4906c3b87214d665fc593349477c1d23a495b73d4a27b5f493aec7635dd9cd1f4051d310c9d41ba2bb16ab68231f07269880f10e21b41e3033146002d5ba26f385cb44d68d5c77c072b5836d68fe2e0fde1d55d7e21a6b34b990658d7faaea072a3015d81a37b5816e240a45638f8e83d945faa0ac858a822455aa3e73cb8b440ddba7a01bedf05ea967b9642ba9e960278a19caa886478221b7f6b979e459252967bf3cb29e1844c195456fbb41918b9ddb569f0a7de7f29af6720cbfa0cc6af39804a46104aa623b1eb1184a0df6db5a949e
  | 6 => 0x1bd98c7b7bbb2eca540a357c6ff76af01af3e0100d79603c25c7dd874168852800938712fb29afbf22100f14feb7fdf77b768c14e93f6b42dcf58d59f4b630e8d24a223da91d2222ad8bc2354664877ef3d4c45727d23acd6eb1a0c6f4e95480ef65d81dfcf54244c15a53b6405031036bafc26a0379b6a55cb98bcfcfe526cab8cd8a63ead0e87df0ee22bafe372833e04506d6dc4163700dd2427cc2d9e97026b191e0c35892d23ea66add93b2a1edd313f3e37ee647b439a465a37dd6a0462012f47e01a1e3da5d0929a4535b7b046e121d16bb3323b1e4a39c2474ae58f027cb40a6642d776392d6d2aba1d8304221dbec89a2e034cc429d276d9065cae7d6419ba2f2206a1298b9fc9bc1a0eac9a87505ddb0f2a73b3dbb281909daa4e4cb745f8a5791298d17f4fcb8e37a4267259ad869988c67613e1f2c4f0cf8a010248a5b0a2b29fbd4cc5c7c6813bb065cb40fb09b2fed9095bb9895415a391225f5b9ab787bbeca8fe120a089e29b40aee93b401b8722165f7fc3fe4fe9057007fc940d9e267deebae7ec274946541adc658aab250c96e3faa7c68829db7d39bb9f37dac44357de026d4250b71b9e991b4d698b9c22af5dd410a2f31e978264f2268080a262408b95d5c2653cea16f792e866fc5be162f5bfd3fdce0b986d798ba902441ffc8
  | 7 => 0x4a894e6f559e2470036458366d6e131128e2d1688f90fa967c56b74075b57c70ee9c8761c552f9b40495891e05dce4e3334237293efd1f43fede4886c67707d946c04dce3a817a91cc20f9368b931d0fdc4b4821979c788a72ac71e28eadaa535ead72ae1842b9b71898d7da31205cdca91bbeb627dfbf29d85cd393065b9795db9914af1197238812f6d76c7c14e7db4d764046520799b1341876ce44bf6f68cbceaefb4ba167d0b6912703043cfc273fce0abd11f2f0ec17d3316cb1f8b7c7c96ff0066a07af327919a780daccc05e7452996a62985503984d26169794eb00b8e435ce3848d6db74c4030d0f53eaaa7d2793e134982eb69a2d5636adcf7106337a53a3ccdeafbce888f1564c1d9970e4110e489c0e77a4fb39af6fc622504e7cadc89326c9f79b952d5ed14f61786392305c26cf3f09b8b55e4b121fbf71c476284c67b225a68da90d65bb7d0d20a72ca380a7905fc40cc0ed03bc94c25cdf78ae47319dd3c88987f35cf63b5830ee930c1a6c68559b5586fad1b6dba2d203b7cc445aa57660a05349523a636434dc32502e6f30c8841d5385f870e3ceed32edddd24a9c3f517befb83c4349644dc2a9f23e0cb6430a4c879ed3ad74f75f31fc5d11fa90706a43a4e8a0c6d1f8238bb0c814e6ae5feeb982249d0947229fd062a19ab18a7
  | _ => 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic51.Packed
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13824 : AtomSource grid51 6 13824 :=
  storeProjection grid51 CommonBands.hb27648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13888 : AtomSource grid51 6 13888 :=
  storeProjection grid51 CommonBands.hb27776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T13952 : AtomSource grid51 6 13952 :=
  storeProjection grid51 CommonBands.hb27904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14016 : AtomSource grid51 6 14016 :=
  storeProjection grid51 CommonBands.hb28032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14080 : AtomSource grid51 6 14080 :=
  storeProjection grid51 CommonBands.hb28160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14080 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14144 : AtomSource grid51 6 14144 :=
  storeProjection grid51 CommonBands.hb28288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14208 : AtomSource grid51 6 14208 :=
  storeProjection grid51 CommonBands.hb28416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T14272 : AtomSource grid51 6 14272 :=
  storeProjection grid51 CommonBands.hb28544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14272 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def columnSegment51T0D9 : AtomSource grid51 9 0 :=
  (sourceJoin (sourceJoin (sourceJoin published51T0 published51T64) (sourceJoin published51T128 published51T192)) (sourceJoin (sourceJoin published51T256 published51T320) (sourceJoin published51T384 published51T448)))

noncomputable def columnSegment51T512D9 : AtomSource grid51 9 512 :=
  (sourceJoin (sourceJoin (sourceJoin published51T512 published51T576) (sourceJoin published51T640 published51T704)) (sourceJoin (sourceJoin published51T768 published51T832) (sourceJoin published51T896 published51T960)))

noncomputable def columnSegment51T0D10 : AtomSource grid51 10 0 :=
  (sourceJoin columnSegment51T0D9 columnSegment51T512D9)

noncomputable def columnSegment51T1024D9 : AtomSource grid51 9 1024 :=
  (sourceJoin (sourceJoin (sourceJoin published51T1024 published51T1088) (sourceJoin published51T1152 published51T1216)) (sourceJoin (sourceJoin published51T1280 published51T1344) (sourceJoin published51T1408 published51T1472)))

noncomputable def columnSegment51T1536D9 : AtomSource grid51 9 1536 :=
  (sourceJoin (sourceJoin (sourceJoin published51T1536 published51T1600) (sourceJoin published51T1664 published51T1728)) (sourceJoin (sourceJoin published51T1792 published51T1856) (sourceJoin published51T1920 published51T1984)))

noncomputable def columnSegment51T1024D10 : AtomSource grid51 10 1024 :=
  (sourceJoin columnSegment51T1024D9 columnSegment51T1536D9)

noncomputable def columnSegment51T0D11 : AtomSource grid51 11 0 :=
  (sourceJoin columnSegment51T0D10 columnSegment51T1024D10)

noncomputable def columnSegment51T2048D9 : AtomSource grid51 9 2048 :=
  (sourceJoin (sourceJoin (sourceJoin published51T2048 published51T2112) (sourceJoin published51T2176 published51T2240)) (sourceJoin (sourceJoin published51T2304 published51T2368) (sourceJoin published51T2432 published51T2496)))

noncomputable def columnSegment51T2560D9 : AtomSource grid51 9 2560 :=
  (sourceJoin (sourceJoin (sourceJoin published51T2560 published51T2624) (sourceJoin published51T2688 published51T2752)) (sourceJoin (sourceJoin published51T2816 published51T2880) (sourceJoin published51T2944 published51T3008)))

noncomputable def columnSegment51T2048D10 : AtomSource grid51 10 2048 :=
  (sourceJoin columnSegment51T2048D9 columnSegment51T2560D9)

noncomputable def columnSegment51T3072D9 : AtomSource grid51 9 3072 :=
  (sourceJoin (sourceJoin (sourceJoin published51T3072 published51T3136) (sourceJoin published51T3200 published51T3264)) (sourceJoin (sourceJoin published51T3328 published51T3392) (sourceJoin published51T3456 published51T3520)))

noncomputable def columnSegment51T3584D9 : AtomSource grid51 9 3584 :=
  (sourceJoin (sourceJoin (sourceJoin published51T3584 published51T3648) (sourceJoin published51T3712 published51T3776)) (sourceJoin (sourceJoin published51T3840 published51T3904) (sourceJoin published51T3968 published51T4032)))

noncomputable def columnSegment51T3072D10 : AtomSource grid51 10 3072 :=
  (sourceJoin columnSegment51T3072D9 columnSegment51T3584D9)

noncomputable def columnSegment51T2048D11 : AtomSource grid51 11 2048 :=
  (sourceJoin columnSegment51T2048D10 columnSegment51T3072D10)

noncomputable def columnSegment51T0D12 : AtomSource grid51 12 0 :=
  (sourceJoin columnSegment51T0D11 columnSegment51T2048D11)

noncomputable def columnSegment51T4096D9 : AtomSource grid51 9 4096 :=
  (sourceJoin (sourceJoin (sourceJoin published51T4096 published51T4160) (sourceJoin published51T4224 published51T4288)) (sourceJoin (sourceJoin published51T4352 published51T4416) (sourceJoin published51T4480 published51T4544)))

noncomputable def columnSegment51T4608D9 : AtomSource grid51 9 4608 :=
  (sourceJoin (sourceJoin (sourceJoin published51T4608 published51T4672) (sourceJoin published51T4736 published51T4800)) (sourceJoin (sourceJoin published51T4864 published51T4928) (sourceJoin published51T4992 published51T5056)))

noncomputable def columnSegment51T4096D10 : AtomSource grid51 10 4096 :=
  (sourceJoin columnSegment51T4096D9 columnSegment51T4608D9)

noncomputable def columnSegment51T5120D9 : AtomSource grid51 9 5120 :=
  (sourceJoin (sourceJoin (sourceJoin published51T5120 published51T5184) (sourceJoin published51T5248 published51T5312)) (sourceJoin (sourceJoin published51T5376 published51T5440) (sourceJoin published51T5504 published51T5568)))

noncomputable def columnSegment51T5632D9 : AtomSource grid51 9 5632 :=
  (sourceJoin (sourceJoin (sourceJoin published51T5632 published51T5696) (sourceJoin published51T5760 published51T5824)) (sourceJoin (sourceJoin published51T5888 published51T5952) (sourceJoin published51T6016 published51T6080)))

noncomputable def columnSegment51T5120D10 : AtomSource grid51 10 5120 :=
  (sourceJoin columnSegment51T5120D9 columnSegment51T5632D9)

noncomputable def columnSegment51T4096D11 : AtomSource grid51 11 4096 :=
  (sourceJoin columnSegment51T4096D10 columnSegment51T5120D10)

noncomputable def columnSegment51T6144D9 : AtomSource grid51 9 6144 :=
  (sourceJoin (sourceJoin (sourceJoin published51T6144 published51T6208) (sourceJoin published51T6272 published51T6336)) (sourceJoin (sourceJoin published51T6400 published51T6464) (sourceJoin published51T6528 published51T6592)))

noncomputable def columnSegment51T6656D9 : AtomSource grid51 9 6656 :=
  (sourceJoin (sourceJoin (sourceJoin published51T6656 published51T6720) (sourceJoin published51T6784 published51T6848)) (sourceJoin (sourceJoin published51T6912 published51T6976) (sourceJoin published51T7040 published51T7104)))

noncomputable def columnSegment51T6144D10 : AtomSource grid51 10 6144 :=
  (sourceJoin columnSegment51T6144D9 columnSegment51T6656D9)

noncomputable def columnSegment51T7168D9 : AtomSource grid51 9 7168 :=
  (sourceJoin (sourceJoin (sourceJoin published51T7168 published51T7232) (sourceJoin published51T7296 published51T7360)) (sourceJoin (sourceJoin published51T7424 published51T7488) (sourceJoin published51T7552 published51T7616)))

noncomputable def columnSegment51T7680D9 : AtomSource grid51 9 7680 :=
  (sourceJoin (sourceJoin (sourceJoin published51T7680 published51T7744) (sourceJoin published51T7808 published51T7872)) (sourceJoin (sourceJoin published51T7936 published51T8000) (sourceJoin published51T8064 published51T8128)))

noncomputable def columnSegment51T7168D10 : AtomSource grid51 10 7168 :=
  (sourceJoin columnSegment51T7168D9 columnSegment51T7680D9)

noncomputable def columnSegment51T6144D11 : AtomSource grid51 11 6144 :=
  (sourceJoin columnSegment51T6144D10 columnSegment51T7168D10)

noncomputable def columnSegment51T4096D12 : AtomSource grid51 12 4096 :=
  (sourceJoin columnSegment51T4096D11 columnSegment51T6144D11)

noncomputable def columnSegment51T0D13 : AtomSource grid51 13 0 :=
  (sourceJoin columnSegment51T0D12 columnSegment51T4096D12)

noncomputable def columnSegment51T8192D9 : AtomSource grid51 9 8192 :=
  (sourceJoin (sourceJoin (sourceJoin published51T8192 published51T8256) (sourceJoin published51T8320 published51T8384)) (sourceJoin (sourceJoin published51T8448 published51T8512) (sourceJoin published51T8576 published51T8640)))

noncomputable def columnSegment51T8704D9 : AtomSource grid51 9 8704 :=
  (sourceJoin (sourceJoin (sourceJoin published51T8704 published51T8768) (sourceJoin published51T8832 published51T8896)) (sourceJoin (sourceJoin published51T8960 published51T9024) (sourceJoin published51T9088 published51T9152)))

noncomputable def columnSegment51T8192D10 : AtomSource grid51 10 8192 :=
  (sourceJoin columnSegment51T8192D9 columnSegment51T8704D9)

noncomputable def columnSegment51T9216D9 : AtomSource grid51 9 9216 :=
  (sourceJoin (sourceJoin (sourceJoin published51T9216 published51T9280) (sourceJoin published51T9344 published51T9408)) (sourceJoin (sourceJoin published51T9472 published51T9536) (sourceJoin published51T9600 published51T9664)))

noncomputable def columnSegment51T9728D9 : AtomSource grid51 9 9728 :=
  (sourceJoin (sourceJoin (sourceJoin published51T9728 published51T9792) (sourceJoin published51T9856 published51T9920)) (sourceJoin (sourceJoin published51T9984 published51T10048) (sourceJoin published51T10112 published51T10176)))

noncomputable def columnSegment51T9216D10 : AtomSource grid51 10 9216 :=
  (sourceJoin columnSegment51T9216D9 columnSegment51T9728D9)

noncomputable def columnSegment51T8192D11 : AtomSource grid51 11 8192 :=
  (sourceJoin columnSegment51T8192D10 columnSegment51T9216D10)

noncomputable def columnSegment51T10240D9 : AtomSource grid51 9 10240 :=
  (sourceJoin (sourceJoin (sourceJoin published51T10240 published51T10304) (sourceJoin published51T10368 published51T10432)) (sourceJoin (sourceJoin published51T10496 published51T10560) (sourceJoin published51T10624 published51T10688)))

noncomputable def columnSegment51T10752D9 : AtomSource grid51 9 10752 :=
  (sourceJoin (sourceJoin (sourceJoin published51T10752 published51T10816) (sourceJoin published51T10880 published51T10944)) (sourceJoin (sourceJoin published51T11008 published51T11072) (sourceJoin published51T11136 published51T11200)))

noncomputable def columnSegment51T10240D10 : AtomSource grid51 10 10240 :=
  (sourceJoin columnSegment51T10240D9 columnSegment51T10752D9)

noncomputable def columnSegment51T11264D9 : AtomSource grid51 9 11264 :=
  (sourceJoin (sourceJoin (sourceJoin published51T11264 published51T11328) (sourceJoin published51T11392 published51T11456)) (sourceJoin (sourceJoin published51T11520 published51T11584) (sourceJoin published51T11648 published51T11712)))

noncomputable def columnSegment51T11776D9 : AtomSource grid51 9 11776 :=
  (sourceJoin (sourceJoin (sourceJoin published51T11776 published51T11840) (sourceJoin published51T11904 published51T11968)) (sourceJoin (sourceJoin published51T12032 published51T12096) (sourceJoin published51T12160 published51T12224)))

noncomputable def columnSegment51T11264D10 : AtomSource grid51 10 11264 :=
  (sourceJoin columnSegment51T11264D9 columnSegment51T11776D9)

noncomputable def columnSegment51T10240D11 : AtomSource grid51 11 10240 :=
  (sourceJoin columnSegment51T10240D10 columnSegment51T11264D10)

noncomputable def columnSegment51T8192D12 : AtomSource grid51 12 8192 :=
  (sourceJoin columnSegment51T8192D11 columnSegment51T10240D11)

noncomputable def columnSegment51T12288D9 : AtomSource grid51 9 12288 :=
  (sourceJoin (sourceJoin (sourceJoin published51T12288 published51T12352) (sourceJoin published51T12416 published51T12480)) (sourceJoin (sourceJoin published51T12544 published51T12608) (sourceJoin published51T12672 published51T12736)))

noncomputable def columnSegment51T12800D9 : AtomSource grid51 9 12800 :=
  (sourceJoin (sourceJoin (sourceJoin published51T12800 published51T12864) (sourceJoin published51T12928 published51T12992)) (sourceJoin (sourceJoin published51T13056 published51T13120) (sourceJoin published51T13184 published51T13248)))

noncomputable def columnSegment51T12288D10 : AtomSource grid51 10 12288 :=
  (sourceJoin columnSegment51T12288D9 columnSegment51T12800D9)

noncomputable def columnSegment51T13312D9 : AtomSource grid51 9 13312 :=
  (sourceJoin (sourceJoin (sourceJoin published51T13312 published51T13376) (sourceJoin published51T13440 published51T13504)) (sourceJoin (sourceJoin published51T13568 published51T13632) (sourceJoin published51T13696 published51T13760)))

noncomputable def columnSegment51T13824D9 : AtomSource grid51 9 13824 :=
  (sourceJoin (sourceJoin (sourceJoin published51T13824 published51T13888) (sourceJoin published51T13952 published51T14016)) (sourceJoin (sourceJoin published51T14080 published51T14144) (sourceJoin published51T14208 published51T14272)))

noncomputable def columnSegment51T13312D10 : AtomSource grid51 10 13312 :=
  (sourceJoin columnSegment51T13312D9 columnSegment51T13824D9)

noncomputable def columnSegment51T12288D11 : AtomSource grid51 11 12288 :=
  (sourceJoin columnSegment51T12288D10 columnSegment51T13312D10)

noncomputable def columnSegment51T14336D9 : AtomSource grid51 9 14336 :=
  (sourceJoin (sourceJoin (sourceJoin published51T14336 published51T14400) (sourceJoin published51T14464 published51T14528)) (sourceJoin (sourceJoin published51T14592 published51T14656) (sourceJoin published51T14720 published51T14784)))

noncomputable def columnSegment51T14848D9 : AtomSource grid51 9 14848 :=
  (sourceJoin (sourceJoin (sourceJoin published51T14848 published51T14912) (sourceJoin published51T14976 published51T15040)) (sourceJoin (sourceJoin published51T15104 published51T15168) (sourceJoin published51T15232 published51T15296)))

noncomputable def columnSegment51T14336D10 : AtomSource grid51 10 14336 :=
  (sourceJoin columnSegment51T14336D9 columnSegment51T14848D9)

noncomputable def columnSegment51T15360D9 : AtomSource grid51 9 15360 :=
  (sourceJoin (sourceJoin (sourceJoin published51T15360 published51T15424) (sourceJoin published51T15488 published51T15552)) (sourceJoin (sourceJoin published51T15616 (sourceJoin published51T15680 published51T15712)) (sourceJoin (sourceJoin published51T15744 published51T15776) (sourceJoin published51T15808 published51T15840))))

noncomputable def columnSegment51T15872D9 : AtomSource grid51 9 15872 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin published51T15872 published51T15904) (sourceJoin published51T15936 published51T15968)) (sourceJoin (sourceJoin published51T16000 published51T16032) (sourceJoin published51T16064 published51T16096))) (sourceJoin (sourceJoin (sourceJoin published51T16128 published51T16160) (sourceJoin published51T16192 published51T16224)) (sourceJoin (sourceJoin published51T16256 published51T16288) (sourceJoin published51T16320 published51T16352))))

noncomputable def columnSegment51T15360D10 : AtomSource grid51 10 15360 :=
  (sourceJoin columnSegment51T15360D9 columnSegment51T15872D9)

noncomputable def columnSegment51T14336D11 : AtomSource grid51 11 14336 :=
  (sourceJoin columnSegment51T14336D10 columnSegment51T15360D10)

noncomputable def columnSegment51T12288D12 : AtomSource grid51 12 12288 :=
  (sourceJoin columnSegment51T12288D11 columnSegment51T14336D11)

noncomputable def columnSegment51T8192D13 : AtomSource grid51 13 8192 :=
  (sourceJoin columnSegment51T8192D12 columnSegment51T12288D12)

noncomputable def columnSegment51T0D14 : AtomSource grid51 14 0 :=
  (sourceJoin columnSegment51T0D13 columnSegment51T8192D13)

noncomputable def columnSegment51T16384D9 : AtomSource grid51 9 16384 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published51T16384 published51T16400) (sourceJoin published51T16416 published51T16432)) (sourceJoin (sourceJoin published51T16448 published51T16464) (sourceJoin published51T16480 published51T16496))) (sourceJoin (sourceJoin (sourceJoin published51T16512 published51T16528) (sourceJoin published51T16544 published51T16560)) (sourceJoin (sourceJoin published51T16576 published51T16592) (sourceJoin published51T16608 published51T16624)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published51T16640 published51T16656) (sourceJoin published51T16672 published51T16688)) (sourceJoin (sourceJoin published51T16704 published51T16720) (sourceJoin published51T16736 published51T16752))) (sourceJoin (sourceJoin (sourceJoin published51T16768 published51T16784) (sourceJoin published51T16800 published51T16816)) (sourceJoin (sourceJoin published51T16832 published51T16848) (sourceJoin published51T16864 published51T16880)))))

noncomputable def columnSegment51T16896D9 : AtomSource grid51 9 16896 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published51T16896 published51T16912) (sourceJoin published51T16928 published51T16944)) (sourceJoin (sourceJoin published51T16960 published51T16976) (sourceJoin published51T16992 published51T17008))) (sourceJoin (sourceJoin (sourceJoin published51T17024 published51T17040) (sourceJoin published51T17056 published51T17072)) (sourceJoin (sourceJoin published51T17088 (sourceJoin published51T17104 published51T17112)) (sourceJoin (sourceJoin published51T17120 published51T17128) (sourceJoin published51T17136 published51T17144))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published51T17152 published51T17160) (sourceJoin published51T17168 published51T17176)) (sourceJoin (sourceJoin published51T17184 published51T17192) (sourceJoin published51T17200 published51T17208))) (sourceJoin (sourceJoin (sourceJoin published51T17216 published51T17224) (sourceJoin published51T17232 published51T17240)) (sourceJoin (sourceJoin published51T17248 published51T17256) (sourceJoin published51T17264 published51T17272)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published51T17280 published51T17288) (sourceJoin published51T17296 published51T17304)) (sourceJoin (sourceJoin published51T17312 published51T17320) (sourceJoin published51T17328 published51T17336))) (sourceJoin (sourceJoin (sourceJoin published51T17344 published51T17352) (sourceJoin published51T17360 (sourceJoin (sourceJoin published51T17368 (sourceEmpty grid51 (by decide))) (sourceEmpty grid51 (by decide))))) (sourceEmpty grid51 (by decide))))))

noncomputable def columnSegment51T16384D10 : AtomSource grid51 10 16384 :=
  (sourceJoin columnSegment51T16384D9 columnSegment51T16896D9)

noncomputable def columnSegment51T16384D11 : AtomSource grid51 11 16384 :=
  (sourceJoin columnSegment51T16384D10 (sourceEmpty grid51 (by decide)))

noncomputable def columnSegment51T16384D12 : AtomSource grid51 12 16384 :=
  (sourceJoin columnSegment51T16384D11 (sourceEmpty grid51 (by decide)))

noncomputable def columnSegment51T16384D13 : AtomSource grid51 13 16384 :=
  (sourceJoin columnSegment51T16384D12 (sourceEmpty grid51 (by decide)))

noncomputable def columnSegment51T16384D14 : AtomSource grid51 14 16384 :=
  (sourceJoin columnSegment51T16384D13 (sourceEmpty grid51 (by decide)))

noncomputable def columnSegment51T0D15 : AtomSource grid51 15 0 :=
  (sourceJoin columnSegment51T0D14 columnSegment51T16384D14)

noncomputable def publishedFirst51 : GridRow grid51 1 := initialFromSource grid51 columnSegment51T0D15 (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def assembleSegments51 {a : ℕ} (ha : a < 51)
    (part0 : {v : ℕ // v=columnSegment51T0D9.data a})
    (part1 : {v : ℕ // v=columnSegment51T512D9.data a})
    (part2 : {v : ℕ // v=columnSegment51T1024D9.data a})
    (part3 : {v : ℕ // v=columnSegment51T1536D9.data a})
    (part4 : {v : ℕ // v=columnSegment51T2048D9.data a})
    (part5 : {v : ℕ // v=columnSegment51T2560D9.data a})
    (part6 : {v : ℕ // v=columnSegment51T3072D9.data a})
    (part7 : {v : ℕ // v=columnSegment51T3584D9.data a})
    (part8 : {v : ℕ // v=columnSegment51T4096D9.data a})
    (part9 : {v : ℕ // v=columnSegment51T4608D9.data a})
    (part10 : {v : ℕ // v=columnSegment51T5120D9.data a})
    (part11 : {v : ℕ // v=columnSegment51T5632D9.data a})
    (part12 : {v : ℕ // v=columnSegment51T6144D9.data a})
    (part13 : {v : ℕ // v=columnSegment51T6656D9.data a})
    (part14 : {v : ℕ // v=columnSegment51T7168D9.data a})
    (part15 : {v : ℕ // v=columnSegment51T7680D9.data a})
    (part16 : {v : ℕ // v=columnSegment51T8192D9.data a})
    (part17 : {v : ℕ // v=columnSegment51T8704D9.data a})
    (part18 : {v : ℕ // v=columnSegment51T9216D9.data a})
    (part19 : {v : ℕ // v=columnSegment51T9728D9.data a})
    (part20 : {v : ℕ // v=columnSegment51T10240D9.data a})
    (part21 : {v : ℕ // v=columnSegment51T10752D9.data a})
    (part22 : {v : ℕ // v=columnSegment51T11264D9.data a})
    (part23 : {v : ℕ // v=columnSegment51T11776D9.data a})
    (part24 : {v : ℕ // v=columnSegment51T12288D9.data a})
    (part25 : {v : ℕ // v=columnSegment51T12800D9.data a})
    (part26 : {v : ℕ // v=columnSegment51T13312D9.data a})
    (part27 : {v : ℕ // v=columnSegment51T13824D9.data a})
    (part28 : {v : ℕ // v=columnSegment51T14336D9.data a})
    (part29 : {v : ℕ // v=columnSegment51T14848D9.data a})
    (part30 : {v : ℕ // v=columnSegment51T15360D9.data a})
    (part31 : {v : ℕ // v=columnSegment51T15872D9.data a})
    (part32 : {v : ℕ // v=columnSegment51T16384D9.data a})
    (part33 : {v : ℕ // v=columnSegment51T16896D9.data a}) : AtomColumn grid51 15 0 a :=
  (combineColumns (g:=grid51) (d:=14) (t:=0) (a:=a)
    (combineColumns (g:=grid51) (d:=13) (t:=0) (a:=a)
      (combineColumns (g:=grid51) (d:=12) (t:=0) (a:=a)
        (combineColumns (g:=grid51) (d:=11) (t:=0) (a:=a)
          (combineColumns (g:=grid51) (d:=10) (t:=0) (a:=a)
            (combineColumns (g:=grid51) (d:=9) (t:=0) (a:=a)
              (columnOfSource columnSegment51T0D9 ha part0)
              (columnOfSource columnSegment51T512D9 ha part1))
            (combineColumns (g:=grid51) (d:=9) (t:=1024) (a:=a)
              (columnOfSource columnSegment51T1024D9 ha part2)
              (columnOfSource columnSegment51T1536D9 ha part3)))
          (combineColumns (g:=grid51) (d:=10) (t:=2048) (a:=a)
            (combineColumns (g:=grid51) (d:=9) (t:=2048) (a:=a)
              (columnOfSource columnSegment51T2048D9 ha part4)
              (columnOfSource columnSegment51T2560D9 ha part5))
            (combineColumns (g:=grid51) (d:=9) (t:=3072) (a:=a)
              (columnOfSource columnSegment51T3072D9 ha part6)
              (columnOfSource columnSegment51T3584D9 ha part7))))
        (combineColumns (g:=grid51) (d:=11) (t:=4096) (a:=a)
          (combineColumns (g:=grid51) (d:=10) (t:=4096) (a:=a)
            (combineColumns (g:=grid51) (d:=9) (t:=4096) (a:=a)
              (columnOfSource columnSegment51T4096D9 ha part8)
              (columnOfSource columnSegment51T4608D9 ha part9))
            (combineColumns (g:=grid51) (d:=9) (t:=5120) (a:=a)
              (columnOfSource columnSegment51T5120D9 ha part10)
              (columnOfSource columnSegment51T5632D9 ha part11)))
          (combineColumns (g:=grid51) (d:=10) (t:=6144) (a:=a)
            (combineColumns (g:=grid51) (d:=9) (t:=6144) (a:=a)
              (columnOfSource columnSegment51T6144D9 ha part12)
              (columnOfSource columnSegment51T6656D9 ha part13))
            (combineColumns (g:=grid51) (d:=9) (t:=7168) (a:=a)
              (columnOfSource columnSegment51T7168D9 ha part14)
              (columnOfSource columnSegment51T7680D9 ha part15)))))
      (combineColumns (g:=grid51) (d:=12) (t:=8192) (a:=a)
        (combineColumns (g:=grid51) (d:=11) (t:=8192) (a:=a)
          (combineColumns (g:=grid51) (d:=10) (t:=8192) (a:=a)
            (combineColumns (g:=grid51) (d:=9) (t:=8192) (a:=a)
              (columnOfSource columnSegment51T8192D9 ha part16)
              (columnOfSource columnSegment51T8704D9 ha part17))
            (combineColumns (g:=grid51) (d:=9) (t:=9216) (a:=a)
              (columnOfSource columnSegment51T9216D9 ha part18)
              (columnOfSource columnSegment51T9728D9 ha part19)))
          (combineColumns (g:=grid51) (d:=10) (t:=10240) (a:=a)
            (combineColumns (g:=grid51) (d:=9) (t:=10240) (a:=a)
              (columnOfSource columnSegment51T10240D9 ha part20)
              (columnOfSource columnSegment51T10752D9 ha part21))
            (combineColumns (g:=grid51) (d:=9) (t:=11264) (a:=a)
              (columnOfSource columnSegment51T11264D9 ha part22)
              (columnOfSource columnSegment51T11776D9 ha part23))))
        (combineColumns (g:=grid51) (d:=11) (t:=12288) (a:=a)
          (combineColumns (g:=grid51) (d:=10) (t:=12288) (a:=a)
            (combineColumns (g:=grid51) (d:=9) (t:=12288) (a:=a)
              (columnOfSource columnSegment51T12288D9 ha part24)
              (columnOfSource columnSegment51T12800D9 ha part25))
            (combineColumns (g:=grid51) (d:=9) (t:=13312) (a:=a)
              (columnOfSource columnSegment51T13312D9 ha part26)
              (columnOfSource columnSegment51T13824D9 ha part27)))
          (combineColumns (g:=grid51) (d:=10) (t:=14336) (a:=a)
            (combineColumns (g:=grid51) (d:=9) (t:=14336) (a:=a)
              (columnOfSource columnSegment51T14336D9 ha part28)
              (columnOfSource columnSegment51T14848D9 ha part29))
            (combineColumns (g:=grid51) (d:=9) (t:=15360) (a:=a)
              (columnOfSource columnSegment51T15360D9 ha part30)
              (columnOfSource columnSegment51T15872D9 ha part31))))))
    (combineColumns (g:=grid51) (d:=13) (t:=16384) (a:=a)
      (combineColumns (g:=grid51) (d:=12) (t:=16384) (a:=a)
        (combineColumns (g:=grid51) (d:=11) (t:=16384) (a:=a)
          (combineColumns (g:=grid51) (d:=10) (t:=16384) (a:=a)
            (combineColumns (g:=grid51) (d:=9) (t:=16384) (a:=a)
              (columnOfSource columnSegment51T16384D9 ha part32)
              (columnOfSource columnSegment51T16896D9 ha part33))
            (emptyColumn (d:=10) (t:=17408) (a:=a) grid51 ha (by decide)))
          (emptyColumn (d:=11) (t:=18432) (a:=a) grid51 ha (by decide)))
        (emptyColumn (d:=12) (t:=20480) (a:=a) grid51 ha (by decide)))
      (emptyColumn (d:=13) (t:=24576) (a:=a) grid51 ha (by decide))))

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C0Details
end SourcePackedColumn51C0Details
open SourcePackedColumn51C0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part0 := savedNatural (columnSegment51T0D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part1 := savedNatural (columnSegment51T512D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part2 := savedNatural (columnSegment51T1024D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part3 := savedNatural (columnSegment51T1536D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part4 := savedNatural (columnSegment51T2048D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part5 := savedNatural (columnSegment51T2560D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part6 := savedNatural (columnSegment51T3072D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part7 := savedNatural (columnSegment51T3584D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part8 := savedNatural (columnSegment51T4096D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part9 := savedNatural (columnSegment51T4608D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part10 := savedNatural (columnSegment51T5120D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part11 := savedNatural (columnSegment51T5632D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part12 := savedNatural (columnSegment51T6144D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part13 := savedNatural (columnSegment51T6656D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part14 := savedNatural (columnSegment51T7168D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part15 := savedNatural (columnSegment51T7680D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part16 := savedNatural (columnSegment51T8192D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part17 := savedNatural (columnSegment51T8704D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part18 := savedNatural (columnSegment51T9216D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part19 := savedNatural (columnSegment51T9728D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part20 := savedNatural (columnSegment51T10240D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part21 := savedNatural (columnSegment51T10752D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part22 := savedNatural (columnSegment51T11264D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part23 := savedNatural (columnSegment51T11776D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part24 := savedNatural (columnSegment51T12288D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part25 := savedNatural (columnSegment51T12800D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part26 := savedNatural (columnSegment51T13312D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part27 := savedNatural (columnSegment51T13824D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part28 := savedNatural (columnSegment51T14336D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part29 := savedNatural (columnSegment51T14848D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part30 := savedNatural (columnSegment51T15360D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part31 := savedNatural (columnSegment51T15872D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part32 := savedNatural (columnSegment51T16384D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.part33 := savedNatural (columnSegment51T16896D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.assembled : AtomColumn grid51 15 0 1 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C0Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A1 : AtomColumn grid51 15 0 1 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C1Details
end SourcePackedColumn51C1Details
open SourcePackedColumn51C1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part0 := savedNatural (columnSegment51T0D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part1 := savedNatural (columnSegment51T512D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part2 := savedNatural (columnSegment51T1024D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part3 := savedNatural (columnSegment51T1536D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part4 := savedNatural (columnSegment51T2048D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part5 := savedNatural (columnSegment51T2560D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part6 := savedNatural (columnSegment51T3072D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part7 := savedNatural (columnSegment51T3584D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part8 := savedNatural (columnSegment51T4096D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part9 := savedNatural (columnSegment51T4608D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part10 := savedNatural (columnSegment51T5120D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part11 := savedNatural (columnSegment51T5632D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part12 := savedNatural (columnSegment51T6144D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part13 := savedNatural (columnSegment51T6656D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part14 := savedNatural (columnSegment51T7168D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part15 := savedNatural (columnSegment51T7680D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part16 := savedNatural (columnSegment51T8192D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part17 := savedNatural (columnSegment51T8704D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part18 := savedNatural (columnSegment51T9216D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part19 := savedNatural (columnSegment51T9728D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part20 := savedNatural (columnSegment51T10240D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part21 := savedNatural (columnSegment51T10752D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part22 := savedNatural (columnSegment51T11264D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part23 := savedNatural (columnSegment51T11776D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part24 := savedNatural (columnSegment51T12288D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part25 := savedNatural (columnSegment51T12800D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part26 := savedNatural (columnSegment51T13312D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part27 := savedNatural (columnSegment51T13824D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part28 := savedNatural (columnSegment51T14336D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part29 := savedNatural (columnSegment51T14848D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part30 := savedNatural (columnSegment51T15360D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part31 := savedNatural (columnSegment51T15872D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part32 := savedNatural (columnSegment51T16384D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.part33 := savedNatural (columnSegment51T16896D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.assembled : AtomColumn grid51 15 0 2 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C1Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A2 : AtomColumn grid51 15 0 2 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C12Details
end SourcePackedColumn51C12Details
open SourcePackedColumn51C12Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part0 := savedNatural (columnSegment51T0D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part1 := savedNatural (columnSegment51T512D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part2 := savedNatural (columnSegment51T1024D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part3 := savedNatural (columnSegment51T1536D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part4 := savedNatural (columnSegment51T2048D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part5 := savedNatural (columnSegment51T2560D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part6 := savedNatural (columnSegment51T3072D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part7 := savedNatural (columnSegment51T3584D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part8 := savedNatural (columnSegment51T4096D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part9 := savedNatural (columnSegment51T4608D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part10 := savedNatural (columnSegment51T5120D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part11 := savedNatural (columnSegment51T5632D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part12 := savedNatural (columnSegment51T6144D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part13 := savedNatural (columnSegment51T6656D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part14 := savedNatural (columnSegment51T7168D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part15 := savedNatural (columnSegment51T7680D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part16 := savedNatural (columnSegment51T8192D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part17 := savedNatural (columnSegment51T8704D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part18 := savedNatural (columnSegment51T9216D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part19 := savedNatural (columnSegment51T9728D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part20 := savedNatural (columnSegment51T10240D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part21 := savedNatural (columnSegment51T10752D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part22 := savedNatural (columnSegment51T11264D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part23 := savedNatural (columnSegment51T11776D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part24 := savedNatural (columnSegment51T12288D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part25 := savedNatural (columnSegment51T12800D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part26 := savedNatural (columnSegment51T13312D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part27 := savedNatural (columnSegment51T13824D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part28 := savedNatural (columnSegment51T14336D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part29 := savedNatural (columnSegment51T14848D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part30 := savedNatural (columnSegment51T15360D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part31 := savedNatural (columnSegment51T15872D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part32 := savedNatural (columnSegment51T16384D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.part33 := savedNatural (columnSegment51T16896D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.assembled : AtomColumn grid51 15 0 20 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C12Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A20 : AtomColumn grid51 15 0 20 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C15Details
end SourcePackedColumn51C15Details
open SourcePackedColumn51C15Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part0 := savedNatural (columnSegment51T0D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part1 := savedNatural (columnSegment51T512D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part2 := savedNatural (columnSegment51T1024D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part3 := savedNatural (columnSegment51T1536D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part4 := savedNatural (columnSegment51T2048D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part5 := savedNatural (columnSegment51T2560D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part6 := savedNatural (columnSegment51T3072D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part7 := savedNatural (columnSegment51T3584D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part8 := savedNatural (columnSegment51T4096D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part9 := savedNatural (columnSegment51T4608D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part10 := savedNatural (columnSegment51T5120D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part11 := savedNatural (columnSegment51T5632D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part12 := savedNatural (columnSegment51T6144D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part13 := savedNatural (columnSegment51T6656D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part14 := savedNatural (columnSegment51T7168D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part15 := savedNatural (columnSegment51T7680D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part16 := savedNatural (columnSegment51T8192D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part17 := savedNatural (columnSegment51T8704D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part18 := savedNatural (columnSegment51T9216D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part19 := savedNatural (columnSegment51T9728D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part20 := savedNatural (columnSegment51T10240D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part21 := savedNatural (columnSegment51T10752D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part22 := savedNatural (columnSegment51T11264D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part23 := savedNatural (columnSegment51T11776D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part24 := savedNatural (columnSegment51T12288D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part25 := savedNatural (columnSegment51T12800D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part26 := savedNatural (columnSegment51T13312D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part27 := savedNatural (columnSegment51T13824D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part28 := savedNatural (columnSegment51T14336D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part29 := savedNatural (columnSegment51T14848D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part30 := savedNatural (columnSegment51T15360D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part31 := savedNatural (columnSegment51T15872D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part32 := savedNatural (columnSegment51T16384D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.part33 := savedNatural (columnSegment51T16896D9.data 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.assembled : AtomColumn grid51 15 0 25 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C15Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A25 : AtomColumn grid51 15 0 25 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C2Details
end SourcePackedColumn51C2Details
open SourcePackedColumn51C2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part0 := savedNatural (columnSegment51T0D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part1 := savedNatural (columnSegment51T512D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part2 := savedNatural (columnSegment51T1024D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part3 := savedNatural (columnSegment51T1536D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part4 := savedNatural (columnSegment51T2048D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part5 := savedNatural (columnSegment51T2560D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part6 := savedNatural (columnSegment51T3072D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part7 := savedNatural (columnSegment51T3584D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part8 := savedNatural (columnSegment51T4096D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part9 := savedNatural (columnSegment51T4608D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part10 := savedNatural (columnSegment51T5120D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part11 := savedNatural (columnSegment51T5632D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part12 := savedNatural (columnSegment51T6144D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part13 := savedNatural (columnSegment51T6656D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part14 := savedNatural (columnSegment51T7168D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part15 := savedNatural (columnSegment51T7680D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part16 := savedNatural (columnSegment51T8192D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part17 := savedNatural (columnSegment51T8704D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part18 := savedNatural (columnSegment51T9216D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part19 := savedNatural (columnSegment51T9728D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part20 := savedNatural (columnSegment51T10240D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part21 := savedNatural (columnSegment51T10752D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part22 := savedNatural (columnSegment51T11264D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part23 := savedNatural (columnSegment51T11776D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part24 := savedNatural (columnSegment51T12288D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part25 := savedNatural (columnSegment51T12800D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part26 := savedNatural (columnSegment51T13312D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part27 := savedNatural (columnSegment51T13824D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part28 := savedNatural (columnSegment51T14336D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part29 := savedNatural (columnSegment51T14848D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part30 := savedNatural (columnSegment51T15360D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part31 := savedNatural (columnSegment51T15872D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part32 := savedNatural (columnSegment51T16384D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.part33 := savedNatural (columnSegment51T16896D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.assembled : AtomColumn grid51 15 0 4 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C2Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A4 : AtomColumn grid51 15 0 4 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C22Details
end SourcePackedColumn51C22Details
open SourcePackedColumn51C22Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part0 := savedNatural (columnSegment51T0D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part1 := savedNatural (columnSegment51T512D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part2 := savedNatural (columnSegment51T1024D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part3 := savedNatural (columnSegment51T1536D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part4 := savedNatural (columnSegment51T2048D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part5 := savedNatural (columnSegment51T2560D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part6 := savedNatural (columnSegment51T3072D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part7 := savedNatural (columnSegment51T3584D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part8 := savedNatural (columnSegment51T4096D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part9 := savedNatural (columnSegment51T4608D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part10 := savedNatural (columnSegment51T5120D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part11 := savedNatural (columnSegment51T5632D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part12 := savedNatural (columnSegment51T6144D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part13 := savedNatural (columnSegment51T6656D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part14 := savedNatural (columnSegment51T7168D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part15 := savedNatural (columnSegment51T7680D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part16 := savedNatural (columnSegment51T8192D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part17 := savedNatural (columnSegment51T8704D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part18 := savedNatural (columnSegment51T9216D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part19 := savedNatural (columnSegment51T9728D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part20 := savedNatural (columnSegment51T10240D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part21 := savedNatural (columnSegment51T10752D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part22 := savedNatural (columnSegment51T11264D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part23 := savedNatural (columnSegment51T11776D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part24 := savedNatural (columnSegment51T12288D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part25 := savedNatural (columnSegment51T12800D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part26 := savedNatural (columnSegment51T13312D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part27 := savedNatural (columnSegment51T13824D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part28 := savedNatural (columnSegment51T14336D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part29 := savedNatural (columnSegment51T14848D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part30 := savedNatural (columnSegment51T15360D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part31 := savedNatural (columnSegment51T15872D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part32 := savedNatural (columnSegment51T16384D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.part33 := savedNatural (columnSegment51T16896D9.data 37)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.assembled : AtomColumn grid51 15 0 37 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C22Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A37 : AtomColumn grid51 15 0 37 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C23Details
end SourcePackedColumn51C23Details
open SourcePackedColumn51C23Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part0 := savedNatural (columnSegment51T0D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part1 := savedNatural (columnSegment51T512D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part2 := savedNatural (columnSegment51T1024D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part3 := savedNatural (columnSegment51T1536D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part4 := savedNatural (columnSegment51T2048D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part5 := savedNatural (columnSegment51T2560D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part6 := savedNatural (columnSegment51T3072D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part7 := savedNatural (columnSegment51T3584D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part8 := savedNatural (columnSegment51T4096D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part9 := savedNatural (columnSegment51T4608D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part10 := savedNatural (columnSegment51T5120D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part11 := savedNatural (columnSegment51T5632D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part12 := savedNatural (columnSegment51T6144D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part13 := savedNatural (columnSegment51T6656D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part14 := savedNatural (columnSegment51T7168D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part15 := savedNatural (columnSegment51T7680D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part16 := savedNatural (columnSegment51T8192D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part17 := savedNatural (columnSegment51T8704D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part18 := savedNatural (columnSegment51T9216D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part19 := savedNatural (columnSegment51T9728D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part20 := savedNatural (columnSegment51T10240D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part21 := savedNatural (columnSegment51T10752D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part22 := savedNatural (columnSegment51T11264D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part23 := savedNatural (columnSegment51T11776D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part24 := savedNatural (columnSegment51T12288D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part25 := savedNatural (columnSegment51T12800D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part26 := savedNatural (columnSegment51T13312D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part27 := savedNatural (columnSegment51T13824D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part28 := savedNatural (columnSegment51T14336D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part29 := savedNatural (columnSegment51T14848D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part30 := savedNatural (columnSegment51T15360D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part31 := savedNatural (columnSegment51T15872D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part32 := savedNatural (columnSegment51T16384D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.part33 := savedNatural (columnSegment51T16896D9.data 38)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.assembled : AtomColumn grid51 15 0 38 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C23Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A38 : AtomColumn grid51 15 0 38 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C28Details
end SourcePackedColumn51C28Details
open SourcePackedColumn51C28Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part0 := savedNatural (columnSegment51T0D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part1 := savedNatural (columnSegment51T512D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part2 := savedNatural (columnSegment51T1024D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part3 := savedNatural (columnSegment51T1536D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part4 := savedNatural (columnSegment51T2048D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part5 := savedNatural (columnSegment51T2560D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part6 := savedNatural (columnSegment51T3072D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part7 := savedNatural (columnSegment51T3584D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part8 := savedNatural (columnSegment51T4096D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part9 := savedNatural (columnSegment51T4608D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part10 := savedNatural (columnSegment51T5120D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part11 := savedNatural (columnSegment51T5632D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part12 := savedNatural (columnSegment51T6144D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part13 := savedNatural (columnSegment51T6656D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part14 := savedNatural (columnSegment51T7168D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part15 := savedNatural (columnSegment51T7680D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part16 := savedNatural (columnSegment51T8192D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part17 := savedNatural (columnSegment51T8704D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part18 := savedNatural (columnSegment51T9216D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part19 := savedNatural (columnSegment51T9728D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part20 := savedNatural (columnSegment51T10240D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part21 := savedNatural (columnSegment51T10752D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part22 := savedNatural (columnSegment51T11264D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part23 := savedNatural (columnSegment51T11776D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part24 := savedNatural (columnSegment51T12288D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part25 := savedNatural (columnSegment51T12800D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part26 := savedNatural (columnSegment51T13312D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part27 := savedNatural (columnSegment51T13824D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part28 := savedNatural (columnSegment51T14336D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part29 := savedNatural (columnSegment51T14848D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part30 := savedNatural (columnSegment51T15360D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part31 := savedNatural (columnSegment51T15872D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part32 := savedNatural (columnSegment51T16384D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.part33 := savedNatural (columnSegment51T16896D9.data 46)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.assembled : AtomColumn grid51 15 0 46 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C28Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A46 : AtomColumn grid51 15 0 46 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C30Details
end SourcePackedColumn51C30Details
open SourcePackedColumn51C30Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part0 := savedNatural (columnSegment51T0D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part1 := savedNatural (columnSegment51T512D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part2 := savedNatural (columnSegment51T1024D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part3 := savedNatural (columnSegment51T1536D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part4 := savedNatural (columnSegment51T2048D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part5 := savedNatural (columnSegment51T2560D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part6 := savedNatural (columnSegment51T3072D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part7 := savedNatural (columnSegment51T3584D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part8 := savedNatural (columnSegment51T4096D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part9 := savedNatural (columnSegment51T4608D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part10 := savedNatural (columnSegment51T5120D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part11 := savedNatural (columnSegment51T5632D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part12 := savedNatural (columnSegment51T6144D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part13 := savedNatural (columnSegment51T6656D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part14 := savedNatural (columnSegment51T7168D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part15 := savedNatural (columnSegment51T7680D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part16 := savedNatural (columnSegment51T8192D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part17 := savedNatural (columnSegment51T8704D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part18 := savedNatural (columnSegment51T9216D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part19 := savedNatural (columnSegment51T9728D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part20 := savedNatural (columnSegment51T10240D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part21 := savedNatural (columnSegment51T10752D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part22 := savedNatural (columnSegment51T11264D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part23 := savedNatural (columnSegment51T11776D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part24 := savedNatural (columnSegment51T12288D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part25 := savedNatural (columnSegment51T12800D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part26 := savedNatural (columnSegment51T13312D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part27 := savedNatural (columnSegment51T13824D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part28 := savedNatural (columnSegment51T14336D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part29 := savedNatural (columnSegment51T14848D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part30 := savedNatural (columnSegment51T15360D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part31 := savedNatural (columnSegment51T15872D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part32 := savedNatural (columnSegment51T16384D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.part33 := savedNatural (columnSegment51T16896D9.data 49)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.assembled : AtomColumn grid51 15 0 49 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C30Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A49 : AtomColumn grid51 15 0 49 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C8Details
end SourcePackedColumn51C8Details
open SourcePackedColumn51C8Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part0 := savedNatural (columnSegment51T0D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part1 := savedNatural (columnSegment51T512D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part2 := savedNatural (columnSegment51T1024D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part3 := savedNatural (columnSegment51T1536D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part4 := savedNatural (columnSegment51T2048D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part5 := savedNatural (columnSegment51T2560D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part6 := savedNatural (columnSegment51T3072D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part7 := savedNatural (columnSegment51T3584D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part8 := savedNatural (columnSegment51T4096D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part9 := savedNatural (columnSegment51T4608D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part10 := savedNatural (columnSegment51T5120D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part11 := savedNatural (columnSegment51T5632D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part12 := savedNatural (columnSegment51T6144D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part13 := savedNatural (columnSegment51T6656D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part14 := savedNatural (columnSegment51T7168D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part15 := savedNatural (columnSegment51T7680D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part16 := savedNatural (columnSegment51T8192D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part17 := savedNatural (columnSegment51T8704D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part18 := savedNatural (columnSegment51T9216D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part19 := savedNatural (columnSegment51T9728D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part20 := savedNatural (columnSegment51T10240D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part21 := savedNatural (columnSegment51T10752D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part22 := savedNatural (columnSegment51T11264D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part23 := savedNatural (columnSegment51T11776D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part24 := savedNatural (columnSegment51T12288D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part25 := savedNatural (columnSegment51T12800D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part26 := savedNatural (columnSegment51T13312D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part27 := savedNatural (columnSegment51T13824D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part28 := savedNatural (columnSegment51T14336D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part29 := savedNatural (columnSegment51T14848D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part30 := savedNatural (columnSegment51T15360D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part31 := savedNatural (columnSegment51T15872D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part32 := savedNatural (columnSegment51T16384D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.part33 := savedNatural (columnSegment51T16896D9.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.assembled : AtomColumn grid51 15 0 13 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C8Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A13 : AtomColumn grid51 15 0 13 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn51C9Details
end SourcePackedColumn51C9Details
open SourcePackedColumn51C9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part0 := savedNatural (columnSegment51T0D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part1 := savedNatural (columnSegment51T512D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part2 := savedNatural (columnSegment51T1024D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part3 := savedNatural (columnSegment51T1536D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part4 := savedNatural (columnSegment51T2048D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part5 := savedNatural (columnSegment51T2560D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part6 := savedNatural (columnSegment51T3072D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part7 := savedNatural (columnSegment51T3584D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part8 := savedNatural (columnSegment51T4096D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part9 := savedNatural (columnSegment51T4608D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part10 := savedNatural (columnSegment51T5120D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part11 := savedNatural (columnSegment51T5632D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part12 := savedNatural (columnSegment51T6144D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part13 := savedNatural (columnSegment51T6656D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part14 := savedNatural (columnSegment51T7168D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part15 := savedNatural (columnSegment51T7680D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part16 := savedNatural (columnSegment51T8192D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part17 := savedNatural (columnSegment51T8704D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part18 := savedNatural (columnSegment51T9216D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part19 := savedNatural (columnSegment51T9728D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part20 := savedNatural (columnSegment51T10240D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part21 := savedNatural (columnSegment51T10752D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part22 := savedNatural (columnSegment51T11264D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part23 := savedNatural (columnSegment51T11776D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part24 := savedNatural (columnSegment51T12288D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part25 := savedNatural (columnSegment51T12800D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part26 := savedNatural (columnSegment51T13312D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part27 := savedNatural (columnSegment51T13824D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part28 := savedNatural (columnSegment51T14336D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part29 := savedNatural (columnSegment51T14848D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part30 := savedNatural (columnSegment51T15360D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part31 := savedNatural (columnSegment51T15872D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part32 := savedNatural (columnSegment51T16384D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.part33 := savedNatural (columnSegment51T16896D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.assembled : AtomColumn grid51 15 0 14 :=
  assembleSegments51 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn51C9Details.numeral := savedNatural assembled.data

noncomputable def compactColumn51A14 : AtomColumn grid51 15 0 14 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

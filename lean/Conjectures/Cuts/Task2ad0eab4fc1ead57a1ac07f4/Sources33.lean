import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources102
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources103
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources105
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources106
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources108
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources109
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources11
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources115
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42

section
namespace Goldbach.SmallCompositeAP

abbrev density27 : ℚ := 44144787456000/(304250263527210*18)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis10Certificate : PLift (∀ i j : Fin 18, expression 10 i.val j.val = coefficient 10 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis10 : ∀ i j : Fin 18, expression 10 i.val j.val = coefficient 10 i.val j.val := basis10Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis6Certificate : PLift (∀ i j : Fin 18, expression 6 i.val j.val = coefficient 6 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis6 : ∀ i j : Fin 18, expression 6 i.val j.val = coefficient 6 i.val j.val := basis6Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C3P0D4Details
end SourceFineClass15C3P0D4Details
open SourceFineClass15C3P0D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C3P0D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 0 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P0 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P1 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P2 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P3 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P4 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P5 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P6 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P7 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P8 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P9 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P10 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P11 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P12 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P13 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P14 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P15 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C3P0D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 0 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C4P208D4Details
end SourceFineClass15C4P208D4Details
open SourceFineClass15C4P208D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C4P208D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 208 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P208 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P209 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P210 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P211 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P212 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P213 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P214 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P215 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P216 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P217 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P218 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P219 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P220 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P221 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P222 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 4)) fineVerified15P223 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C4P208D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 4) 208 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C5P96D4Details
end SourceFineClass15C5P96D4Details
open SourceFineClass15C5P96D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C5P96D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 96 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P96 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P97 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P98 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P99 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P100 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P101 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P102 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P103 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P104 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P105 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P106 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P107 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P108 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P109 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P110 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P111 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C5P96D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 96 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceGeometryTable524288P1S1Details
end SourceGeometryTable524288P1S1Details
open SourceGeometryTable524288P1S1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P1S1Details.original : GeometryColumns 12 (fun i => phaseLower bandLayout524288 1 1 (0+i)) (fun i => phaseStop bandLayout524288 1 1 (0+i)) :=
  phaseGeometry _ phaseRoom524288 1 1 0 12 (by decide) fastEdges524288_1_1.property (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P1S1Details.numlower : {v : ℕ // v=original.lower} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P1S1Details.numstop : {v : ℕ // v=original.stop} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable524288P1S1Details.numroot : {v : ℕ // v=original.root} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

noncomputable def geo524288_1_1 : GeometryColumns 12 (phaseLower bandLayout524288 1 1) (phaseStop bandLayout524288 1 1) := RegionSpec.atZero (original.memo numlower numstop numroot)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid27 := referenceWith (r:=9) residueMap27 residueMap27_valid (by decide) (by decide)
  (by norm_num [Mesh.seed,seed524288,Edges.scale])

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density27Certificate : PLift (ErrorBound 27 LogShort.wheel (1061683200/131710070791) (110008960/323323)) :=
  ⟨by
  have origin : ShiftLimits 27 3233230 829440 23848670 24678110 928200600 2754233 (prefixStage3233230.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage3233230 profile3233230 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density27 : ErrorBound 27 LogShort.wheel (1061683200/131710070791) (110008960/323323) := wheel_density27Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket27

namespace SourceBucketTable27Details
end SourceBucketTable27Details
open SourceBucketTable27Details

private def SourceBucketTable27Details.counts (a : ℕ) := lane 32 a 0x7aff4d007aff5600000000007aff56007aff5a00000000007aff64007aff5400000000007aff5a007aff6300000000007aff5b007aff5600000000007aff47007aff4600000000007aff5f007aff4b00000000007aff52007aff5b00000000007aff52007aff6500000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0xdd5cf1000000dde495df0000de6d0cfc0000def6a06a0000df810c220000e00c52d10000e0982cfd0000e126151c0000e1b4e3650000e2449ac90000e2d4ef3c0000e36681de0000e3f9aa020000e48e1cf80000e52337880000e5bbaec20000e654d6cc0000e6ee57d80000e7888c1f0000e82540cf0000e8c2b04c0000e9607dd80000e9ff08d40000eaa039120000eb435b120000ebe6e2110000ec8b34880000ed2fed780000edd6ae5e0000ee7dd8ce0000ef2787930000efd35e4b0000f08251be0000f1322e280000f1e3e3d90000f29689ee0000f34a9d650000f400a1380000f4b7a1410000f57020c40000f62a26160000f6e63d440000f7a4fb960000f865e72c0000f9299d7c0000f9ef9ea60000fab7610d0000fb8053650000fc4ceba40000fd1a22d80000fde93cc20000feba42570000ff8c94cb0001005f8f3e00010135e1a4000102105bb0000102eb8b08000103c82884000104a6f44300010587f96b00010669bee90001074dcd3400010834303f0001091e917400010a0b692600010af915f600010be94b3600010cdc16dd00010dd352d100010ecd4cb600010fcfe114000110d3738e000111dd24a4000112ea0111000113f9053a0001150c73d000011622258b0001173c7a930001185e10d500011982278f00011aa782b000011bcf6f2300011cfca15f00011e2de7ee00011f61f6920001209a49fe000121d41070000123154ae0000124580dd7000125a2b506000126f3f4ee000128489ab8000129a441f200012b055b6a00012c6a2ee700012dd4bfc900012f453e1d000130bdf29a0001323d0e3c000133c08df1000135464968000136d795730001387027b400013a1ac54300013bcad68600013d7daf1800013f36321900014103c17b000142e1a01a000144c2e56f000146ab1de80001489e258f00014a94e30a00014c9718ad00014ea54f90000150c01aa2000152f140fb0001552719760001576b8426000159ba123d00015c0dd45400015e6c4618000160ed353c00016394ca9700016643462d000168fffc0900016bc4083c00016eaf32cf000171a2b688000174b06e2d000177da3bbf00017b17e8ab00017e754aac000181f4e6d100018580887f0001894d764500018d28981900019130f03c00019559cc2900019a06960500019edf4b1b0001a3cf31090001a8f02c510001ae2b27820001b39d59ed0001b98cde890001bfea3b620001c69a18120001cdd6a8360001d54767ae0001dd29de850001e5d2def30001eec706720001f8beab2b000203fc0dc5000210451a4a000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x40076ec00b6e400761f4ddb34007552a6eaf40074860feab40073b984fdd40072ed0622a40072208f6e14007154355d14007087e7d074006fbba6d8d4006eef6e2cf4006e23465d74006d5733f5e4006c8b329f04006bbf39f114006af36d46e4006a27a96b7400695bea127400689033b1740067c49ce1f40066f90f3dd400662d862784006562064624006496a705740063cb5f5a240063001c7bc4006234e32b74006169ae921400609e923224005fd37a8bf4005f08803d74005e3d9ec9d4005d72e0cea4005ca82d0ca4005bdd8dd324005b12f8f234005a4873aa9400597e036c340058b39de6f40057e948660400571f0300c4005654d3718400558abf81b40054c0c1dff40053f6e09ab400532d161af40052635d0ea4005199af9e240050d025af44005006a191e4004f3d2f8a44004e73cfa9c4004daa7bee44004ce12e6384004c17ffc6b4004b4ef6e284004a85f48c140049bcfeee040048f41cb3d400482b4dfdd400476285d3c4004699d172640045d13114e4004508b271d4004440486454004377e55b640042af9741a40041e75e325400411f48bc140040574909b4003f8f8bd064003ec7d62454003e004e7424003d38de1834003c717d66d4003baa3c7d14003ae30bbbf4003a1bfb7b840039551d280400388e4fcbd40037c78aff54003700d7399400363a465534003573cfc9840034ad6b33f40033e721a464003320e1399400325acf15a4003194c628940030ceecd2840030093a78c4002f439bbd44002e7e251184002db8ccedf4002cf3899094002c2e659144002b696196f4002aa488dc740029dfd1661400291b3033840028569a82240027923e51240026ce055f1400260a218ec400254656cdb4002482987fa40023bef3a6040022fbaac414002238a62914002175af84c40020b2d52154001ff025cc24001f2d8511c4001e6b10ba84001da8c9cf14001ce6b14a04001c24e8c5a4001b6330b814001aa1aad4440019e046e3c400191ef4383400185dc4931400179d01bf040016dcb2175400161c764ef400155c62fbf400149c6437940013dccf4ac400131d50424400125e14338400119f1d9f540010e056bbd4001021d9ba04000f63a975e4000ea5934234000de805cd24000d2a94f0a4000c6d7c3df4000bb0a083c4000af4aa9e54000a38fba43400097d7123d40008c231b77400080718cd5400074c4f6d440006922f50f40005d8989f5400051f632984000466c933f40003ae65ef640002f674bee400023f3c1e340001884524340000d221341400001ce9c543ffff68615b1400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x40076ec02988400761f4fc554007552a8c20400748611b9240073b986c5640072ed080cb4007220915ef40071543760f4007087e9c684006fbba89ea4006eef6fdfc4006e234807a4006d57357db4006c8b342f64006bbf3b8a04006af36eb844006a27aac15400695beb534400689034c6040067c49e05f40066f91068b400662d875af4006562078224006496a835640063cb6075840063001d7834006234e40354006169af6d1400609e92f574005fd37b4f34005f08813414005e3d9fe354005d72e1c714005ca82de104005bdd8eb864005b12f9bd74005a487483c400597e047a540058b39ef0840057e949900400571f044974005654d4af6400558ac0b8c40054c0c323840053f6e1c85400532d175b540052635e4154005199b0de740050d026c514005006a2b194004f3d30a694004e73d0e144004daa7d3bd4004ce12fb114004c18012724004b4ef85de4004a85f5d6340049bd0022140048f41dc0e400482b4efb9400476286e2f4004699d294940045d1323a54004508b3b6d400444049d8c4004377e6c2340042af9879140041e75f427400411f49c8f400405749fb74003f8f8ce074003ec7d743e4003e004f6994003d38dee1d4003c717e1f84003baa3d3644003ae30c5104003a1bfc18f40039551dd25400388e508f440037c78bb134003700d8071400363a46fe54003573d086d40034ad6c02340033e7227b04003320e207d400325acfc564003194c6fed40030ceedc8840030093b4354002f439c7f74002e7e25e604002db8cdd844002cf38a7214002c2e666e54002b69624f14002aa4899e940029dfd20f4400291b30fa940028569b19040027923ec4140026ce05f22400260a220844002546571f7400248298f3940023bef43e240022fbab55c4002238a6ad84002175b026240020b2d5b094001ff02668e4001f2d85ae84001e6b115bc4001da8ca6824001ce6b20c04001c24e9af04001b6331a994001aa1ab97f40019e047afa400191ef524b400185dc56da400179d02a6940016dcb32c7400161c778cb400155c64319400149c6546340013dcd030e400131d50fec400125e150ec400119f1e74e40010e0579fe4001021da9984000f63aa3534000ea5940ca4000de806b634000d2a95bcd4000c6d7d0194000bb0a134c4000af4ab4764000a38fc552400097d71cce40008c2324a4400080719618400074c4ff6840006923000040005d899563400051f63d894000466c9bd740003ae665f140002f675223400023f3c89440001884583c40000d2218be400001ce9ff33ffff6861835400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.counts_at_baseCertificate : PLift (∀ a : Fin 27, a.val.Coprime 27 → counts a.val=wheelStage27.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable27Details.counts_at_base : ∀ a : Fin 27, a.val.Coprime 27 → counts a.val=wheelStage27.count a.val (10^9) := SourceBucketTable27Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density27*fixedSlope (divisorRep i.val) ∧
    density27*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density27 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable27Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density27*fixedSlope (divisorRep i.val) ∧
    density27*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable27Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 1 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 1 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 1 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 1 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 1 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 2 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 2 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 2 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 2 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 2 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 4 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 4 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 4 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 4 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 4 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds5Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 5 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 5 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 5 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds5 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 5 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 5 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds5Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds7Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 7 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 7 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 7 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds7 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 7 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 7 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds7Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 8 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 8 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 8 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 8 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 8 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds10Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 10 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 10 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 10 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds10 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 10 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 10 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds10Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds11Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 11 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 11 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 11 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds11 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 11 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 11 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds13Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 13 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 13 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 13 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds13 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 13 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 13 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds13Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds14Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 14 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 14 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 14 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds14 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 14 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 14 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds14Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds16Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 16 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 16 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 16 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds16 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 16 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 16 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds17Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 17 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 17 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 17 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds17 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 17 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 17 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds17Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds19Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 19 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 19 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 19 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds19 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 19 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 19 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds19Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds20Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 20 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 20 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 20 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds20 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 20 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 20 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds20Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds22Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 22 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 22 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 22 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds22 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 22 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 22 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds22Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds23Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 23 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 23 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 23 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds23 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 23 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 23 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds23Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds25Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 25 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 25 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 25 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds25 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 25 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 25 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds25Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable27Details.bounds26Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 26 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 26 (divisorRep i.val) counts density27 ≤ offsetHigh i.val) :=
  ⟨checkOffset 27 26 counts density27 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable27Details.bounds26 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 27 26 (divisorRep i.val) counts density27 ∧
    storedOffset true 27 26 (divisorRep i.val) counts density27 ≤ offsetHigh i.val := SourceBucketTable27Details.bounds26Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 27) (hc : a.Coprime 27) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density27*fixedSlope b ∧ density27*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 27 a b wheelStage27.count density27 ∧
    fixedOffset true 27 a b wheelStage27.count density27 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 27, r.val.Coprime 27 → offsetLow i.val ≤ storedOffset false 27 r.val (divisorRep i.val) counts density27 ∧
      storedOffset true 27 r.val (divisorRep i.val) counts density27 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 27) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 3 27) h)
    · exact bounds4 i
    · exact bounds5 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 6 27) h)
    · exact bounds7 i
    · exact bounds8 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 9 27) h)
    · exact bounds10 i
    · exact bounds11 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 12 27) h)
    · exact bounds13 i
    · exact bounds14 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 15 27) h)
    · exact bounds16 i
    · exact bounds17 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 18 27) h)
    · exact bounds19 i
    · exact bounds20 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 21 27) h)
    · exact bounds22 i
    · exact bounds23 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 24 27) h)
    · exact bounds25 i
    · exact bounds26 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 27 a (divisorRep i.val) counts density27=fixedOffset u 27 a b wheelStage27.count density27 := by
    rw [← storedOffset_rep u 27 a b counts density27 hb]
    exact storedOffset_eq u density27 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket27

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T0 : AtomSource grid27 7 0 :=
  storeProjection grid27 CommonBands.b0k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T128 : AtomSource grid27 7 128 :=
  storeProjection grid27 CommonBands.b128k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T256 : AtomSource grid27 7 256 :=
  storeProjection grid27 CommonBands.b256k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T384 : AtomSource grid27 7 384 :=
  storeProjection grid27 CommonBands.b384k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T512 : AtomSource grid27 7 512 :=
  storeProjection grid27 CommonBands.b512k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T640 : AtomSource grid27 7 640 :=
  storeProjection grid27 CommonBands.b640k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T768 : AtomSource grid27 7 768 :=
  storeProjection grid27 CommonBands.b768k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T896 : AtomSource grid27 7 896 :=
  storeProjection grid27 CommonBands.b896k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T1024 : AtomSource grid27 7 1024 :=
  storeProjection grid27 CommonBands.b1024k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T1152 : AtomSource grid27 7 1152 :=
  storeProjection grid27 CommonBands.b1152k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T1280 : AtomSource grid27 7 1280 :=
  storeProjection grid27 CommonBands.b1280k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T1408 : AtomSource grid27 7 1408 :=
  storeProjection grid27 CommonBands.b1408k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T1536 : AtomSource grid27 7 1536 :=
  storeProjection grid27 CommonBands.b1536k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T1664 : AtomSource grid27 7 1664 :=
  storeProjection grid27 CommonBands.b1664k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T1792 : AtomSource grid27 7 1792 :=
  storeProjection grid27 CommonBands.b1792k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T1920 : AtomSource grid27 7 1920 :=
  storeProjection grid27 CommonBands.b1920k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T10240 : AtomSource grid27 7 10240 :=
  storeProjection grid27 CommonBands.b10240k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T10368 : AtomSource grid27 7 10368 :=
  storeProjection grid27 CommonBands.b10368k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T10496 : AtomSource grid27 7 10496 :=
  storeProjection grid27 CommonBands.b10496k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T10624 : AtomSource grid27 7 10624 :=
  storeProjection grid27 CommonBands.b10624k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T10752 : AtomSource grid27 7 10752 :=
  storeProjection grid27 CommonBands.b10752k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T10880 : AtomSource grid27 7 10880 :=
  storeProjection grid27 CommonBands.b10880k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T11008 : AtomSource grid27 7 11008 :=
  storeProjection grid27 CommonBands.b11008k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T11136 : AtomSource grid27 7 11136 :=
  storeProjection grid27 CommonBands.b11136k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T11264 : AtomSource grid27 7 11264 :=
  storeProjection grid27 CommonBands.b11264k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T11392 : AtomSource grid27 7 11392 :=
  storeProjection grid27 CommonBands.b11392k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T11520 : AtomSource grid27 7 11520 :=
  storeProjection grid27 CommonBands.b11520k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T11648 : AtomSource grid27 7 11648 :=
  storeProjection grid27 CommonBands.b11648k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T11776 : AtomSource grid27 7 11776 :=
  storeProjection grid27 CommonBands.b11776k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T11904 : AtomSource grid27 7 11904 :=
  storeProjection grid27 CommonBands.b11904k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T12032 : AtomSource grid27 7 12032 :=
  storeProjection grid27 CommonBands.b12032k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T12160 : AtomSource grid27 7 12160 :=
  storeProjection grid27 CommonBands.b12160k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T12288 : AtomSource grid27 7 12288 :=
  storeProjection grid27 CommonBands.b12288k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T12416 : AtomSource grid27 7 12416 :=
  storeProjection grid27 CommonBands.b12416k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T12544 : AtomSource grid27 7 12544 :=
  storeProjection grid27 CommonBands.b12544k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T12672 : AtomSource grid27 7 12672 :=
  storeProjection grid27 CommonBands.b12672k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T12800 : AtomSource grid27 7 12800 :=
  storeProjection grid27 CommonBands.b12800k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T12928 : AtomSource grid27 7 12928 :=
  storeProjection grid27 CommonBands.b12928k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T13056 : AtomSource grid27 7 13056 :=
  storeProjection grid27 CommonBands.b13056k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T13184 : AtomSource grid27 7 13184 :=
  storeProjection grid27 CommonBands.b13184k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T13312 : AtomSource grid27 7 13312 :=
  storeProjection grid27 CommonBands.b13312k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T13440 : AtomSource grid27 7 13440 :=
  storeProjection grid27 CommonBands.b13440k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T13568 : AtomSource grid27 7 13568 :=
  storeProjection grid27 CommonBands.b13568k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T13696 : AtomSource grid27 7 13696 :=
  storeProjection grid27 CommonBands.b13696k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T13824 : AtomSource grid27 7 13824 :=
  storeProjection grid27 CommonBands.b13824k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T13952 : AtomSource grid27 7 13952 :=
  storeProjection grid27 CommonBands.b13952k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T14080 : AtomSource grid27 7 14080 :=
  storeProjection grid27 CommonBands.b14080k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T14208 : AtomSource grid27 7 14208 :=
  storeProjection grid27 CommonBands.b14208k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T15360 : AtomSource grid27 7 15360 :=
  storeProjection grid27 CommonBands.b15360k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T15488 : AtomSource grid27 7 15488 :=
  storeProjection grid27 CommonBands.b15488k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T15616 : AtomSource grid27 7 15616 :=
  storeProjection grid27 CommonBands.b15616k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T15744 : AtomSource grid27 7 15744 :=
  storeProjection grid27 CommonBands.b15744k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T15872 : AtomSource grid27 7 15872 :=
  storeProjection grid27 CommonBands.b15872k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T16000 : AtomSource grid27 7 16000 :=
  storeProjection grid27 CommonBands.b16000k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T16128 : AtomSource grid27 7 16128 :=
  storeProjection grid27 CommonBands.b16128k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T16256 : AtomSource grid27 7 16256 :=
  storeProjection grid27 CommonBands.b16256k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T16384 : AtomSource grid27 7 16384 :=
  storeProjection grid27 CommonBands.b16384k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T16512 : AtomSource grid27 7 16512 :=
  storeProjection grid27 CommonBands.b16512k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T16640 : AtomSource grid27 7 16640 :=
  storeProjection grid27 CommonBands.b16640k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T16768 : AtomSource grid27 7 16768 :=
  storeProjection grid27 CommonBands.b16768k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T16896 : AtomSource grid27 7 16896 :=
  storeProjection grid27 CommonBands.b16896k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T17024 : AtomSource grid27 7 17024 :=
  storeProjection grid27 CommonBands.b17024k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T17152 : AtomSource grid27 7 17152 :=
  storeProjection grid27 CommonBands.b17152k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T17280 : AtomSource grid27 7 17280 :=
  storeProjection grid27 CommonBands.b17280k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T19456 : AtomSource grid27 7 19456 :=
  storeProjection grid27 CommonBands.b19456k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T19584 : AtomSource grid27 7 19584 :=
  storeProjection grid27 CommonBands.b19584k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T19712 : AtomSource grid27 7 19712 :=
  storeProjection grid27 CommonBands.b19712k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T19840 : AtomSource grid27 7 19840 :=
  storeProjection grid27 CommonBands.b19840k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T19968 : AtomSource grid27 7 19968 :=
  storeProjection grid27 CommonBands.b19968k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T20096 : AtomSource grid27 7 20096 :=
  storeProjection grid27 CommonBands.b20096k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T20224 : AtomSource grid27 7 20224 :=
  storeProjection grid27 CommonBands.b20224k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T20352 : AtomSource grid27 7 20352 :=
  storeProjection grid27 CommonBands.b20352k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T2048 : AtomSource grid27 7 2048 :=
  storeProjection grid27 CommonBands.b2048k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T2176 : AtomSource grid27 7 2176 :=
  storeProjection grid27 CommonBands.b2176k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T2304 : AtomSource grid27 7 2304 :=
  storeProjection grid27 CommonBands.b2304k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T2432 : AtomSource grid27 7 2432 :=
  storeProjection grid27 CommonBands.b2432k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T2560 : AtomSource grid27 7 2560 :=
  storeProjection grid27 CommonBands.b2560k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T2688 : AtomSource grid27 7 2688 :=
  storeProjection grid27 CommonBands.b2688k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T2816 : AtomSource grid27 7 2816 :=
  storeProjection grid27 CommonBands.b2816k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T2944 : AtomSource grid27 7 2944 :=
  storeProjection grid27 CommonBands.b2944k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T22528 : AtomSource grid27 7 22528 :=
  storeProjection grid27 CommonBands.b22528k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T22656 : AtomSource grid27 7 22656 :=
  storeProjection grid27 CommonBands.b22656k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T22784 : AtomSource grid27 7 22784 :=
  storeProjection grid27 CommonBands.b22784k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T22912 : AtomSource grid27 7 22912 :=
  storeProjection grid27 CommonBands.b22912k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T23040 : AtomSource grid27 7 23040 :=
  storeProjection grid27 CommonBands.b23040k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T23168 : AtomSource grid27 7 23168 :=
  storeProjection grid27 CommonBands.b23168k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T23296 : AtomSource grid27 7 23296 :=
  storeProjection grid27 CommonBands.b23296k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T23424 : AtomSource grid27 7 23424 :=
  storeProjection grid27 CommonBands.b23424k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T23552 : AtomSource grid27 7 23552 :=
  storeProjection grid27 CommonBands.b23552k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T23680 : AtomSource grid27 7 23680 :=
  storeProjection grid27 CommonBands.b23680k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T23808 : AtomSource grid27 7 23808 :=
  storeProjection grid27 CommonBands.b23808k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T23936 : AtomSource grid27 7 23936 :=
  storeProjection grid27 CommonBands.b23936k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T24064 : AtomSource grid27 7 24064 :=
  storeProjection grid27 CommonBands.b24064k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T24192 : AtomSource grid27 7 24192 :=
  storeProjection grid27 CommonBands.b24192k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T24320 : AtomSource grid27 7 24320 :=
  storeProjection grid27 CommonBands.b24320k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T24448 : AtomSource grid27 7 24448 :=
  storeProjection grid27 CommonBands.b24448k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T24576 : AtomSource grid27 7 24576 :=
  storeProjection grid27 CommonBands.b24576k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T24704 : AtomSource grid27 7 24704 :=
  storeProjection grid27 CommonBands.b24704k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T24832 : AtomSource grid27 7 24832 :=
  storeProjection grid27 CommonBands.b24832k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T24960 : AtomSource grid27 7 24960 :=
  storeProjection grid27 CommonBands.b24960k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T25088 : AtomSource grid27 7 25088 :=
  storeProjection grid27 CommonBands.b25088k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T25216 : AtomSource grid27 7 25216 :=
  storeProjection grid27 CommonBands.b25216k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T25344 : AtomSource grid27 7 25344 :=
  storeProjection grid27 CommonBands.b25344k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T25472 : AtomSource grid27 7 25472 :=
  storeProjection grid27 CommonBands.b25472k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T25600 : AtomSource grid27 7 25600 :=
  storeProjection grid27 CommonBands.b25600k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T25728 : AtomSource grid27 7 25728 :=
  storeProjection grid27 CommonBands.b25728k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T25856 : AtomSource grid27 7 25856 :=
  storeProjection grid27 CommonBands.b25856k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T25984 : AtomSource grid27 7 25984 :=
  storeProjection grid27 CommonBands.b25984k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T26112 : AtomSource grid27 7 26112 :=
  storeProjection grid27 CommonBands.b26112k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T26240 : AtomSource grid27 7 26240 :=
  storeProjection grid27 CommonBands.b26240k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T26368 : AtomSource grid27 7 26368 :=
  storeProjection grid27 CommonBands.b26368k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T26496 : AtomSource grid27 7 26496 :=
  storeProjection grid27 CommonBands.b26496k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T26624 : AtomSource grid27 7 26624 :=
  storeProjection grid27 CommonBands.b26624k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T26752 : AtomSource grid27 7 26752 :=
  storeProjection grid27 CommonBands.b26752k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T26880 : AtomSource grid27 7 26880 :=
  storeProjection grid27 CommonBands.b26880k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T27008 : AtomSource grid27 7 27008 :=
  storeProjection grid27 CommonBands.b27008k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T27136 : AtomSource grid27 7 27136 :=
  storeProjection grid27 CommonBands.b27136k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T27264 : AtomSource grid27 7 27264 :=
  storeProjection grid27 CommonBands.b27264k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T27392 : AtomSource grid27 7 27392 :=
  storeProjection grid27 CommonBands.b27392k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T27520 : AtomSource grid27 7 27520 :=
  storeProjection grid27 CommonBands.b27520k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T28672 : AtomSource grid27 7 28672 :=
  storeProjection grid27 CommonBands.b28672k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T28800 : AtomSource grid27 7 28800 :=
  storeProjection grid27 CommonBands.b28800k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T28928 : AtomSource grid27 7 28928 :=
  storeProjection grid27 CommonBands.b28928k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T29056 : AtomSource grid27 7 29056 :=
  storeProjection grid27 CommonBands.b29056k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T29184 : AtomSource grid27 7 29184 :=
  storeProjection grid27 CommonBands.b29184k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T29312 : AtomSource grid27 7 29312 :=
  storeProjection grid27 CommonBands.b29312k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T29440 : AtomSource grid27 7 29440 :=
  storeProjection grid27 CommonBands.b29440k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T29568 : AtomSource grid27 7 29568 :=
  storeProjection grid27 CommonBands.b29568k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T29696 : AtomSource grid27 7 29696 :=
  storeProjection grid27 CommonBands.b29696k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T29824 : AtomSource grid27 7 29824 :=
  storeProjection grid27 CommonBands.b29824k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T29952 : AtomSource grid27 7 29952 :=
  storeProjection grid27 CommonBands.b29952k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T30080 : AtomSource grid27 7 30080 :=
  storeProjection grid27 CommonBands.b30080k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T30208 : AtomSource grid27 7 30208 :=
  storeProjection grid27 CommonBands.b30208k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T30336 : AtomSource grid27 7 30336 :=
  storeProjection grid27 CommonBands.b30336k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T30464 : AtomSource grid27 7 30464 :=
  storeProjection grid27 CommonBands.b30464k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T30592 : AtomSource grid27 7 30592 :=
  storeProjection grid27 CommonBands.b30592k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T3072 : AtomSource grid27 7 3072 :=
  storeProjection grid27 CommonBands.b3072k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T3200 : AtomSource grid27 7 3200 :=
  storeProjection grid27 CommonBands.b3200k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T3328 : AtomSource grid27 7 3328 :=
  storeProjection grid27 CommonBands.b3328k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T3456 : AtomSource grid27 7 3456 :=
  storeProjection grid27 CommonBands.b3456k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T3584 : AtomSource grid27 7 3584 :=
  storeProjection grid27 CommonBands.b3584k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T3712 : AtomSource grid27 7 3712 :=
  storeProjection grid27 CommonBands.b3712k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T3840 : AtomSource grid27 7 3840 :=
  storeProjection grid27 CommonBands.b3840k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T3968 : AtomSource grid27 7 3968 :=
  storeProjection grid27 CommonBands.b3968k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T30720 : AtomSource grid27 7 30720 :=
  storeProjection grid27 CommonBands.b30720k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T30848 : AtomSource grid27 7 30848 :=
  storeProjection grid27 CommonBands.b30848k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T30976 : AtomSource grid27 7 30976 :=
  storeProjection grid27 CommonBands.b30976k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31104 : AtomSource grid27 7 31104 :=
  storeProjection grid27 CommonBands.b31104k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31232 : AtomSource grid27 7 31232 :=
  storeProjection grid27 CommonBands.b31232k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31360 : AtomSource grid27 6 31360 :=
  storeProjection grid27 CommonBands.b31360k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31424 : AtomSource grid27 6 31424 :=
  storeProjection grid27 CommonBands.b31424k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31488 : AtomSource grid27 6 31488 :=
  storeProjection grid27 CommonBands.b31488k6 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31552 : AtomSource grid27 6 31552 :=
  storeProjection grid27 CommonBands.b31552k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31616 : AtomSource grid27 6 31616 :=
  storeProjection grid27 CommonBands.b31616k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31680 : AtomSource grid27 6 31680 :=
  storeProjection grid27 CommonBands.b31680k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31744 : AtomSource grid27 6 31744 :=
  storeProjection grid27 CommonBands.b31744k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31808 : AtomSource grid27 6 31808 :=
  storeProjection grid27 CommonBands.b31808k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31872 : AtomSource grid27 6 31872 :=
  storeProjection grid27 CommonBands.b31872k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T31936 : AtomSource grid27 6 31936 :=
  storeProjection grid27 CommonBands.b31936k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32000 : AtomSource grid27 6 32000 :=
  storeProjection grid27 CommonBands.b32000k6 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32064 : AtomSource grid27 6 32064 :=
  storeProjection grid27 CommonBands.b32064k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32128 : AtomSource grid27 6 32128 :=
  storeProjection grid27 CommonBands.b32128k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32192 : AtomSource grid27 6 32192 :=
  storeProjection grid27 CommonBands.b32192k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32256 : AtomSource grid27 6 32256 :=
  storeProjection grid27 CommonBands.b32256k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32320 : AtomSource grid27 6 32320 :=
  storeProjection grid27 CommonBands.b32320k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32384 : AtomSource grid27 6 32384 :=
  storeProjection grid27 CommonBands.b32384k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32448 : AtomSource grid27 6 32448 :=
  storeProjection grid27 CommonBands.b32448k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32512 : AtomSource grid27 6 32512 :=
  storeProjection grid27 CommonBands.b32512k6 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32576 : AtomSource grid27 6 32576 :=
  storeProjection grid27 CommonBands.b32576k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32640 : AtomSource grid27 6 32640 :=
  storeProjection grid27 CommonBands.b32640k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32704 : AtomSource grid27 6 32704 :=
  storeProjection grid27 CommonBands.b32704k6 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32768 : AtomSource grid27 5 32768 :=
  storeProjection grid27 CommonBands.b32768k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32800 : AtomSource grid27 5 32800 :=
  storeProjection grid27 CommonBands.b32800k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32832 : AtomSource grid27 5 32832 :=
  storeProjection grid27 CommonBands.b32832k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32864 : AtomSource grid27 5 32864 :=
  storeProjection grid27 CommonBands.b32864k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32896 : AtomSource grid27 5 32896 :=
  storeProjection grid27 CommonBands.b32896k5 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32928 : AtomSource grid27 5 32928 :=
  storeProjection grid27 CommonBands.b32928k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32960 : AtomSource grid27 5 32960 :=
  storeProjection grid27 CommonBands.b32960k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T32992 : AtomSource grid27 5 32992 :=
  storeProjection grid27 CommonBands.b32992k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33024 : AtomSource grid27 5 33024 :=
  storeProjection grid27 CommonBands.b33024k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33056 : AtomSource grid27 5 33056 :=
  storeProjection grid27 CommonBands.b33056k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33088 : AtomSource grid27 5 33088 :=
  storeProjection grid27 CommonBands.b33088k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33120 : AtomSource grid27 5 33120 :=
  storeProjection grid27 CommonBands.b33120k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33152 : AtomSource grid27 5 33152 :=
  storeProjection grid27 CommonBands.b33152k5 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33184 : AtomSource grid27 5 33184 :=
  storeProjection grid27 CommonBands.b33184k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33216 : AtomSource grid27 5 33216 :=
  storeProjection grid27 CommonBands.b33216k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33248 : AtomSource grid27 5 33248 :=
  storeProjection grid27 CommonBands.b33248k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33280 : AtomSource grid27 5 33280 :=
  storeProjection grid27 CommonBands.b33280k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33312 : AtomSource grid27 5 33312 :=
  storeProjection grid27 CommonBands.b33312k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33344 : AtomSource grid27 5 33344 :=
  storeProjection grid27 CommonBands.b33344k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33376 : AtomSource grid27 5 33376 :=
  storeProjection grid27 CommonBands.b33376k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33408 : AtomSource grid27 5 33408 :=
  storeProjection grid27 CommonBands.b33408k5 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33696 : AtomSource grid27 5 33696 :=
  storeProjection grid27 CommonBands.b33696k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33728 : AtomSource grid27 5 33728 :=
  storeProjection grid27 CommonBands.b33728k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33760 : AtomSource grid27 5 33760 :=
  storeProjection grid27 CommonBands.b33760k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33792 : AtomSource grid27 5 33792 :=
  storeProjection grid27 CommonBands.b33792k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33824 : AtomSource grid27 5 33824 :=
  storeProjection grid27 CommonBands.b33824k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33856 : AtomSource grid27 5 33856 :=
  storeProjection grid27 CommonBands.b33856k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33888 : AtomSource grid27 5 33888 :=
  storeProjection grid27 CommonBands.b33888k5 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T33920 : AtomSource grid27 5 33920 :=
  storeProjection grid27 CommonBands.b33920k5 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34208 : AtomSource grid27 4 34208 :=
  storeProjection grid27 CommonBands.b34208k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34224 : AtomSource grid27 4 34224 :=
  storeProjection grid27 CommonBands.b34224k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34240 : AtomSource grid27 4 34240 :=
  storeProjection grid27 CommonBands.b34240k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34256 : AtomSource grid27 4 34256 :=
  storeProjection grid27 CommonBands.b34256k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34272 : AtomSource grid27 4 34272 :=
  storeProjection grid27 CommonBands.b34272k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34288 : AtomSource grid27 4 34288 :=
  storeProjection grid27 CommonBands.b34288k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34304 : AtomSource grid27 4 34304 :=
  storeProjection grid27 CommonBands.b34304k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34320 : AtomSource grid27 4 34320 :=
  storeProjection grid27 CommonBands.b34320k4 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T4096 : AtomSource grid27 7 4096 :=
  storeProjection grid27 CommonBands.b4096k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T4224 : AtomSource grid27 7 4224 :=
  storeProjection grid27 CommonBands.b4224k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T4352 : AtomSource grid27 7 4352 :=
  storeProjection grid27 CommonBands.b4352k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T4480 : AtomSource grid27 7 4480 :=
  storeProjection grid27 CommonBands.b4480k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T4608 : AtomSource grid27 7 4608 :=
  storeProjection grid27 CommonBands.b4608k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T4736 : AtomSource grid27 7 4736 :=
  storeProjection grid27 CommonBands.b4736k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T4864 : AtomSource grid27 7 4864 :=
  storeProjection grid27 CommonBands.b4864k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T4992 : AtomSource grid27 7 4992 :=
  storeProjection grid27 CommonBands.b4992k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34336 : AtomSource grid27 4 34336 :=
  storeProjection grid27 CommonBands.b34336k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34352 : AtomSource grid27 4 34352 :=
  storeProjection grid27 CommonBands.b34352k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34368 : AtomSource grid27 4 34368 :=
  storeProjection grid27 CommonBands.b34368k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34384 : AtomSource grid27 4 34384 :=
  storeProjection grid27 CommonBands.b34384k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34400 : AtomSource grid27 4 34400 :=
  storeProjection grid27 CommonBands.b34400k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34416 : AtomSource grid27 4 34416 :=
  storeProjection grid27 CommonBands.b34416k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34432 : AtomSource grid27 4 34432 :=
  storeProjection grid27 CommonBands.b34432k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34448 : AtomSource grid27 4 34448 :=
  storeProjection grid27 CommonBands.b34448k4 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34464 : AtomSource grid27 4 34464 :=
  storeProjection grid27 CommonBands.b34464k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34480 : AtomSource grid27 4 34480 :=
  storeProjection grid27 CommonBands.b34480k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34496 : AtomSource grid27 4 34496 :=
  storeProjection grid27 CommonBands.b34496k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34512 : AtomSource grid27 4 34512 :=
  storeProjection grid27 CommonBands.b34512k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34528 : AtomSource grid27 4 34528 :=
  storeProjection grid27 CommonBands.b34528k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34544 : AtomSource grid27 4 34544 :=
  storeProjection grid27 CommonBands.b34544k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34560 : AtomSource grid27 4 34560 :=
  storeProjection grid27 CommonBands.b34560k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34576 : AtomSource grid27 4 34576 :=
  storeProjection grid27 CommonBands.b34576k4 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34592 : AtomSource grid27 4 34592 :=
  storeProjection grid27 CommonBands.b34592k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34608 : AtomSource grid27 4 34608 :=
  storeProjection grid27 CommonBands.b34608k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34624 : AtomSource grid27 4 34624 :=
  storeProjection grid27 CommonBands.b34624k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34640 : AtomSource grid27 4 34640 :=
  storeProjection grid27 CommonBands.b34640k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34656 : AtomSource grid27 4 34656 :=
  storeProjection grid27 CommonBands.b34656k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34672 : AtomSource grid27 4 34672 :=
  storeProjection grid27 CommonBands.b34672k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34688 : AtomSource grid27 4 34688 :=
  storeProjection grid27 CommonBands.b34688k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34704 : AtomSource grid27 4 34704 :=
  storeProjection grid27 CommonBands.b34704k4 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34720 : AtomSource grid27 4 34720 :=
  storeProjection grid27 CommonBands.b34720k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T34736 : AtomSource grid27 2 34736 :=
  storeProjection grid27 CommonBands.b34736k2 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T5120 : AtomSource grid27 7 5120 :=
  storeProjection grid27 CommonBands.b5120k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T5248 : AtomSource grid27 7 5248 :=
  storeProjection grid27 CommonBands.b5248k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T5376 : AtomSource grid27 7 5376 :=
  storeProjection grid27 CommonBands.b5376k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T5504 : AtomSource grid27 7 5504 :=
  storeProjection grid27 CommonBands.b5504k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T5632 : AtomSource grid27 7 5632 :=
  storeProjection grid27 CommonBands.b5632k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T5760 : AtomSource grid27 7 5760 :=
  storeProjection grid27 CommonBands.b5760k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T5888 : AtomSource grid27 7 5888 :=
  storeProjection grid27 CommonBands.b5888k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T6016 : AtomSource grid27 7 6016 :=
  storeProjection grid27 CommonBands.b6016k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T6144 : AtomSource grid27 7 6144 :=
  storeProjection grid27 CommonBands.b6144k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T6272 : AtomSource grid27 7 6272 :=
  storeProjection grid27 CommonBands.b6272k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T6400 : AtomSource grid27 7 6400 :=
  storeProjection grid27 CommonBands.b6400k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T6528 : AtomSource grid27 7 6528 :=
  storeProjection grid27 CommonBands.b6528k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T6656 : AtomSource grid27 7 6656 :=
  storeProjection grid27 CommonBands.b6656k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T6784 : AtomSource grid27 7 6784 :=
  storeProjection grid27 CommonBands.b6784k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T6912 : AtomSource grid27 7 6912 :=
  storeProjection grid27 CommonBands.b6912k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T7040 : AtomSource grid27 7 7040 :=
  storeProjection grid27 CommonBands.b7040k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T8192 : AtomSource grid27 7 8192 :=
  storeProjection grid27 CommonBands.b8192k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T8320 : AtomSource grid27 7 8320 :=
  storeProjection grid27 CommonBands.b8320k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T8448 : AtomSource grid27 7 8448 :=
  storeProjection grid27 CommonBands.b8448k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T8576 : AtomSource grid27 7 8576 :=
  storeProjection grid27 CommonBands.b8576k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T8704 : AtomSource grid27 7 8704 :=
  storeProjection grid27 CommonBands.b8704k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T8832 : AtomSource grid27 7 8832 :=
  storeProjection grid27 CommonBands.b8832k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T8960 : AtomSource grid27 7 8960 :=
  storeProjection grid27 CommonBands.b8960k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T9088 : AtomSource grid27 7 9088 :=
  storeProjection grid27 CommonBands.b9088k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T9216 : AtomSource grid27 7 9216 :=
  storeProjection grid27 CommonBands.b9216k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T9344 : AtomSource grid27 7 9344 :=
  storeProjection grid27 CommonBands.b9344k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T9472 : AtomSource grid27 7 9472 :=
  storeProjection grid27 CommonBands.b9472k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T9600 : AtomSource grid27 7 9600 :=
  storeProjection grid27 CommonBands.b9600k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T9728 : AtomSource grid27 7 9728 :=
  storeProjection grid27 CommonBands.b9728k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T9856 : AtomSource grid27 7 9856 :=
  storeProjection grid27 CommonBands.b9856k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T9984 : AtomSource grid27 7 9984 :=
  storeProjection grid27 CommonBands.b9984k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published27T10112 : AtomSource grid27 7 10112 :=
  storeProjection grid27 CommonBands.b10112k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceUniformTable27Details
end SourceUniformTable27Details
open SourceUniformTable27Details

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceUniformTable27Details.uniformBounds27 : UniformTable 27 wheelStage27.count density27 341 :=
  UniformTable.ofBounds Bucket27.coefficient Bucket27.offsetLow Bucket27.offsetHigh
    Bucket27.lookup (by decide +kernel) (by decide +kernel)

def uniformTable27 : UniformTable 27 wheelStage27.count density27 341 where
  slope := rawSlope Bucket27.coefficient
  low k := ⌊Bucket27.offsetLow k⌋
  high k := ⌈Bucket27.offsetHigh k⌉
  lookup := uniformBounds27.lookup
  leading := uniformBounds27.leading

theorem uniform_density27 : Density.ErrorBound 27 LogShort.wheel (density27:ℝ) ((110008960/323323:ℚ):ℝ) := by
  convert wheel_density27 using 2 <;> norm_num [density27]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def parameters27 : IntegerParameters := ⟨0x40076ec0298940076ec00b6dcfcf0000dd5cf100400761f4fc56400761f4ddb2ce7a0000dde495df4007552a8c214007552a6eaecd250000de6d0cfc400748611b9340074860feaacbd00000def6a06a40073b986c5740073b984fdcca7b0000df810c2240072ed080cc40072ed06229c9260000e00c52d14007220915f040072208f6e0c7d10000e0982cfd4007154376104007154355d0c67c0000e126151c4007087e9c694007087e7d06c5270000e1b4e3654006fbba89eb4006fbba6d8cc3d20000e2449ac94006eef6fdfd4006eef6e2cec27d0000e2d4ef3c4006e234807b4006e23465d6c1280000e36681de4006d57357dc4006d5733f5dbfd30000e3f9aa024006c8b342f74006c8b329efbe7e0000e48e1cf84006bbf3b8a14006bbf39f10bd290000e52337884006af36eb854006af36d46dbbd40000e5bbaec24006a27aac164006a27a96b6ba7f0000e654d6cc400695beb535400695bea126b92a0000e6ee57d8400689034c61400689033b16b7d50000e7888c1f40067c49e06040067c49ce1eb6800000e82540cf40066f91068c40066f90f3dcb52b0000e8c2b04c400662d875b0400662d86277b3d60000e9607dd8400656207823400656206461b2810000e9ff08d44006496a83574006496a7056b12c0000eaa0391240063cb6075940063cb5f5a1afd70000eb435b1240063001d78440063001c7bbae820000ebe6e2114006234e40364006234e32b6ad2d0000ec8b34884006169af6d24006169ae920abd80000ed2fed78400609e92f58400609e92321aa830000edd6ae5e4005fd37b4f44005fd37a8bea92e0000ee7dd8ce4005f08813424005f08803d6a7d90000ef2787934005e3d9fe364005e3d9ec9ca6830000efd35e4b4005d72e1c724005d72e0ce9a52e0000f08251be4005ca82de114005ca82d0c9a3d90000f1322e284005bdd8eb874005bdd8dd31a2840000f1e3e3d94005b12f9bd84005b12f8f22a12f0000f29689ee4005a487483d4005a4873aa89fda0000f34a9d65400597e047a6400597e036c29e850000f400a13840058b39ef0940058b39de6e9d300000f4b7a14140057e94990140057e94865f9bdb0000f57020c4400571f04498400571f0300b9a860000f62a26164005654d4af74005654d371799310000f6e63d44400558ac0b8d400558abf81a97dc0000f7a4fb9640054c0c323940054c0c1dfe96870000f865e72c40053f6e1c8640053f6e09aa95320000f9299d7c400532d175b6400532d161ae93dd0000f9ef9ea640052635e41640052635d0e992880000fab7610d4005199b0de84005199af9e191330000fb80536540050d026c5240050d025af38fde0000fc4ceba44005006a2b1a4005006a191d8e890000fd1a22d84004f3d30a6a4004f3d2f8a38d340000fde93cc24004e73d0e154004e73cfa9b8bdf0000feba42574004daa7d3be4004daa7bee38a8a0000ff8c94cb4004ce12fb124004ce12e63789350001005f8f3e4004c18012734004c17ffc6a87e000010135e1a44004b4ef85df4004b4ef6e27868b000102105bb04004a85f5d644004a85f48c08536000102eb8b0840049bd0022240049bcfeedf83e1000103c8288440048f41dc0f40048f41cb3c828c000104a6f443400482b4efba400482b4dfdc813700010587f96b400476286e30400476285d3b7fe200010669bee94004699d294a4004699d17257e8d0001074dcd3440045d1323a640045d13114d7d3800010834303f4004508b3b6e4004508b271c7be30001091e9174400444049d8d4004440486447a8e00010a0b69264004377e6c244004377e55b5793900010af915f640042af9879240042af9741977e400010be94b3640041e75f42840041e75e324768f00010cdc16dd400411f49c90400411f48bc0753a00010dd352d1400405749fb840040574909a73e500010ecd4cb64003f8f8ce084003f8f8bd05729000010fcfe1144003ec7d743f4003ec7d6244713b000110d3738e4003e004f69a4003e004e7416fe6000111dd24a44003d38dee1e4003d38de1826e91000112ea01114003c717e1f94003c717d66c6d3c000113f9053a4003baa3d3654003baa3c7d06be70001150c73d04003ae30c5114003ae30bbbe6a9200011622258b4003a1bfc1904003a1bfb7b7693d0001173c7a9340039551dd2640039551d27f67e80001185e10d5400388e508f5400388e4fcbc669300011982278f40037c78bb1440037c78aff4653e00011aa782b04003700d80724003700d739863e900011bcf6f23400363a46fe6400363a46552629400011cfca15f4003573d086e4003573cfc97613f00011e2de7ee40034ad6c02440034ad6b33e5fea00011f61f69240033e7227b140033e721a455e950001209a49fe4003320e207e4003320e13985d40000121d41070400325acfc57400325acf1595beb000123154ae04003194c6fee4003194c62885a96000124580dd740030ceedc8940030ceecd275941000125a2b50640030093b43640030093a78b57ec000126f3f4ee4002f439c7f84002f439bbd35697000128489ab84002e7e25e614002e7e251175542000129a441f24002db8cdd854002db8ccede53ed00012b055b6a4002cf38a7224002cf389908529800012c6a2ee74002c2e666e64002c2e65913514300012dd4bfc94002b69624f24002b696196e4fee00012f453e1d4002aa4899ea4002aa488dc64e99000130bdf29a40029dfd20f540029dfd16604d440001323d0e3c400291b30faa400291b303374bef000133c08df140028569b19140028569a8214a9a00013546496840027923ec4240027923e5114945000136d7957340026ce05f2340026ce055f047f00001387027b4400260a22085400260a218eb469b00013a1ac5434002546571f8400254656cda454600013bcad686400248298f3a4002482987f943f100013d7daf1840023bef43e340023bef3a5f429c00013f36321940022fbab55d40022fbaac40414700014103c17b4002238a6ad94002238a62903ff2000142e1a01a4002175b02634002175af84b3e9d000144c2e56f40020b2d5b0a40020b2d52143d48000146ab1de84001ff02668f4001ff025cc13bf30001489e258f4001f2d85ae94001f2d8511b3a9e00014a94e30a4001e6b115bd4001e6b10ba7394900014c9718ad4001da8ca6834001da8c9cf037f400014ea54f904001ce6b20c14001ce6b149f369f000150c01aa24001c24e9af14001c24e8c59354a000152f140fb4001b6331a9a4001b6330b8033f50001552719764001aa1ab9804001aa1aad4332a00001576b842640019e047afb40019e046e3b314b000159ba123d400191ef524c400191ef43822ff600015c0dd454400185dc56db400185dc49302ea100015e6c4618400179d02a6a400179d01bef2d4c000160ed353c40016dcb32c840016dcb21742bf700016394ca97400161c778cc400161c764ee2aa200016643462d400155c6431a400155c62fbe294d000168fffc09400149c65464400149c6437827f800016bc4083c40013dcd030f40013dccf4ab26a300016eaf32cf400131d50fed400131d50423254e000171a2b688400125e150ed400125e1433723f9000174b06e2d400119f1e74f400119f1d9f422a4000177da3bbf40010e0579ff40010e056bbc214f00017b17e8ab4001021da9994001021d9b9f1ffa00017e754aac4000f63aa3544000f63a975d1ea5000181f4e6d14000ea5940cb4000ea5934221d5000018580887f4000de806b644000de805cd11bfb0001894d76454000d2a95bce4000d2a94f091aa600018d2898194000c6d7d01a4000c6d7c3de195100019130f03c4000bb0a134d4000bb0a083b17fc00019559cc294000af4ab4774000af4aa9e416a700019a0696054000a38fc5534000a38fba42155200019edf4b1b400097d71ccf400097d7123c13fd0001a3cf310940008c2324a540008c231b7612a80001a8f02c51400080719619400080718cd411530001ae2b2782400074c4ff69400074c4f6d30ffe0001b39d59ed40006923000140006922f50e0ea90001b98cde8940005d89956440005d8989f40d540001bfea3b62400051f63d8a400051f632970bff0001c69a18124000466c9bd84000466c933e0aaa0001cdd6a83640003ae665f240003ae65ef509550001d54767ae40002f67522440002f674bed08000001dd29de85400023f3c895400023f3c1e206ab0001e5d2def340001884583d40001884524205560001eec7067240000d2218bf40000d22134004010001f8beab2b400001ce9ff4400001ce9c5302ac000203fc0dc53ffff68618363ffff68615b00156000210451a4a4000000000013fffffffffff0156000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def parameters27_correctCertificate : PLift (parameters27.Agrees uniformTable27.slope uniformTable27.budget uniformTable27.offset) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem parameters27_correct : parameters27.Agrees uniformTable27.slope uniformTable27.budget uniformTable27.offset := parameters27_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec27 : RegionSpec 524288 where
  layout := bandLayout524288
  width := 104
  phi := 18
  error := 341
  parameters := parameters27
  slope := uniformTable27.slope
  budget := uniformTable27.budget
  offset := uniformTable27.offset
  agrees := parameters27_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry27P0S2 : regionSpec27.fullGeometry 0 2 :=
  geo524288_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry27P1S2 : regionSpec27.fullGeometry 1 2 :=
  geo524288_1_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace Phase27P0S2Blocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def store (u : Bool) (a d : ℕ) (h : a+2^d≤170731)
    (value : {v : ℕ // v=(regionSpec27.evaluateLocal 0 2 u regionGeometry27P0S2 d a h).data} := by
      refine ⟨?v, ?eq⟩
      case eq => conv => rhs; whnf) :=
  (regionSpec27.evaluateLocal 0 2 u regionGeometry27P0S2 d a h).withValue value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower0 := store false 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower4096 := store false 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower8192 := store false 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower12288 := store false 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower16384 := store false 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower20480 := store false 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower24576 := store false 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower28672 := store false 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower32768 := store false 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower36864 := store false 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower40960 := store false 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower45056 := store false 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower49152 := store false 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower53248 := store false 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower57344 := store false 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower61440 := store false 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower65536 := store false 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower69632 := store false 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower73728 := store false 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower77824 := store false 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower81920 := store false 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower86016 := store false 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower90112 := store false 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower94208 := store false 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower98304 := store false 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower102400 := store false 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower106496 := store false 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower110592 := store false 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower114688 := store false 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower118784 := store false 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower122880 := store false 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower126976 := store false 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower131072 := store false 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower135168 := store false 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower139264 := store false 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower143360 := store false 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower147456 := store false 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower151552 := store false 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower155648 := store false 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower159744 := store false 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower163840 := store false 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower167936 := store false 167936 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower169984 := store false 169984 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170496 := store false 170496 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170624 := store false 170624 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170688 := store false 170688 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170720 := store false 170720 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170728 := store false 170728 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lower170730 := store false 170730 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def lowerPiece : TargetPiece regionSpec27.width (regionSpec27.cell 0 2 false) 0 170731 :=
  (((((lower0).join ((lower4096).join (lower8192))).join ((lower12288).join ((lower16384).join (lower20480)))).join (((lower24576).join ((lower28672).join (lower32768))).join ((lower36864).join ((lower40960).join (lower45056))))).join ((((lower49152).join ((lower53248).join (lower57344))).join ((lower61440).join ((lower65536).join (lower69632)))).join (((lower73728).join ((lower77824).join (lower81920))).join ((lower86016).join ((lower90112).join (lower94208)))))).join (((((lower98304).join ((lower102400).join (lower106496))).join ((lower110592).join ((lower114688).join (lower118784)))).join (((lower122880).join ((lower126976).join (lower131072))).join ((lower135168).join ((lower139264).join (lower143360))))).join ((((lower147456).join ((lower151552).join (lower155648))).join ((lower159744).join ((lower163840).join (lower167936)))).join (((lower169984).join ((lower170496).join (lower170624))).join (((lower170688).join (lower170720)).join ((lower170728).join (lower170730))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper0 := store true 0 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper4096 := store true 4096 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper8192 := store true 8192 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper12288 := store true 12288 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper16384 := store true 16384 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper20480 := store true 20480 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper24576 := store true 24576 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper28672 := store true 28672 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper32768 := store true 32768 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper36864 := store true 36864 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper40960 := store true 40960 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper45056 := store true 45056 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper49152 := store true 49152 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper53248 := store true 53248 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper57344 := store true 57344 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper61440 := store true 61440 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper65536 := store true 65536 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper69632 := store true 69632 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper73728 := store true 73728 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper77824 := store true 77824 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper81920 := store true 81920 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper86016 := store true 86016 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper90112 := store true 90112 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper94208 := store true 94208 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper98304 := store true 98304 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper102400 := store true 102400 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper106496 := store true 106496 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper110592 := store true 110592 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper114688 := store true 114688 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper118784 := store true 118784 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper122880 := store true 122880 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper126976 := store true 126976 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper131072 := store true 131072 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper135168 := store true 135168 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper139264 := store true 139264 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper143360 := store true 143360 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper147456 := store true 147456 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper151552 := store true 151552 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper155648 := store true 155648 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper159744 := store true 159744 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper163840 := store true 163840 12 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper167936 := store true 167936 11 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper169984 := store true 169984 9 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170496 := store true 170496 7 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170624 := store true 170624 6 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170688 := store true 170688 5 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170720 := store true 170720 3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170728 := store true 170728 1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upper170730 := store true 170730 0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def upperPiece : TargetPiece regionSpec27.width (regionSpec27.cell 0 2 true) 0 170731 :=
  (((((upper0).join ((upper4096).join (upper8192))).join ((upper12288).join ((upper16384).join (upper20480)))).join (((upper24576).join ((upper28672).join (upper32768))).join ((upper36864).join ((upper40960).join (upper45056))))).join ((((upper49152).join ((upper53248).join (upper57344))).join ((upper61440).join ((upper65536).join (upper69632)))).join (((upper73728).join ((upper77824).join (upper81920))).join ((upper86016).join ((upper90112).join (upper94208)))))).join (((((upper98304).join ((upper102400).join (upper106496))).join ((upper110592).join ((upper114688).join (upper118784)))).join (((upper122880).join ((upper126976).join (upper131072))).join ((upper135168).join ((upper139264).join (upper143360))))).join ((((upper147456).join ((upper151552).join (upper155648))).join ((upper159744).join ((upper163840).join (upper167936)))).join (((upper169984).join ((upper170496).join (upper170624))).join (((upper170688).join (upper170720)).join ((upper170728).join (upper170730))))))

end Phase27P0S2Blocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue27_0_2_false : {v : ℕ // v=phaseCover bandLayout524288 104 18 341 uniformTable27.slope uniformTable27.budget uniformTable27.offset 0 2 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout524288 phaseRoom524288 _ _ _ (by decide) _ _ _ 0 2 false Phase27P0S2Blocks.lowerPiece)
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def phaseValue27_0_2_true : {v : ℕ // v=phaseCover bandLayout524288 104 18 341 uniformTable27.slope uniformTable27.budget uniformTable27.offset 0 2 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (phaseOfPieces bandLayout524288 phaseRoom524288 _ _ _ (by decide) _ _ _ 0 2 true Phase27P0S2Blocks.upperPiece)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

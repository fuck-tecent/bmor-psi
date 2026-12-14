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
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources107
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources108
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources109
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources11
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21

section
namespace Goldbach.SmallCompositeAP

abbrev density49 : ℚ := 44144787456000/(304250263527210*42)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis16Certificate : PLift (∀ i j : Fin 18, expression 16 i.val j.val = coefficient 16 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis16 : ∀ i j : Fin 18, expression 16 i.val j.val = coefficient 16 i.val j.val := basis16Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fastEdges262144_1_1 : {v : ℕ // v=phaseEdges bandLayout262144 1 1} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (fastPhaseEdges_eq _ phaseRoom262144 1 1)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C0P80D4Details
end SourceFineClass15C0P80D4Details
open SourceFineClass15C0P80D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C0P80D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 80 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P80 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P81 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P82 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P83 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P84 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P85 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P86 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P87 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P88 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P89 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P90 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P91 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P92 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P93 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P94 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P95 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C0P80D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 80 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C2P128D4Details
end SourceFineClass15C2P128D4Details
open SourceFineClass15C2P128D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C2P128D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 128 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P128 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P129 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P130 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P131 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P132 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P133 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P134 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P135 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P136 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P137 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P138 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P139 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P140 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P141 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P142 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P143 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C2P128D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 128 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C2P32D4Details
end SourceFineClass15C2P32D4Details
open SourceFineClass15C2P32D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C2P32D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 32 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P32 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P33 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P34 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P35 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P36 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P37 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P38 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P39 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P40 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P41 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P42 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P43 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P44 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P45 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P46 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P47 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C2P32D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 32 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C5P176D4Details
end SourceFineClass15C5P176D4Details
open SourceFineClass15C5P176D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C5P176D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 176 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P176 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P177 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P178 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P179 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P180 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P181 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P182 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P183 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P184 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P185 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P186 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P187 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P188 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P189 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P190 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P191 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C5P176D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 176 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16848 : AtomSource grid33 4 16848 :=
  storeProjection grid33 CommonBands.hb33696k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16864 : AtomSource grid33 4 16864 :=
  storeProjection grid33 CommonBands.hb33728k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16880 : AtomSource grid33 4 16880 :=
  storeProjection grid33 CommonBands.hb33760k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16896 : AtomSource grid33 4 16896 :=
  storeProjection grid33 CommonBands.hb33792k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16912 : AtomSource grid33 4 16912 :=
  storeProjection grid33 CommonBands.hb33824k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16928 : AtomSource grid33 4 16928 :=
  storeProjection grid33 CommonBands.hb33856k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16944 : AtomSource grid33 4 16944 :=
  storeProjection grid33 CommonBands.hb33888k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16960 : AtomSource grid33 4 16960 :=
  storeProjection grid33 CommonBands.hb33920k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid49 := referenceWith (r:=25) residueMap49 residueMap49_valid (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket49

namespace SourceBucketTable49Details
end SourceBucketTable49Details
open SourceBucketTable49Details

private def SourceBucketTable49Details.counts (a : ℕ) := lane 32 a 0x34b6a50034b6850034b68e0034b6870034b68c0034b695000000000034b6a30034b68e0034b6860034b6890034b6a50034b69e000000000034b6860034b6990034b6a20034b69a0034b6920034b69f000000000034b6890034b6910034b6910034b6a20034b69b0034b697000000000034b6870034b69d0034b68e0034b68b0034b6830034b68d000000000034b6970034b6920034b6970034b6940034b6930034b689000000000034b6930034b6a20034b6910034b6920034b68f0034b68200000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0x5edeb06d00005f18d28400005f534eb500005f8e44bf00005fc9977c0000600548100000604137da0000607e090c000060bb3ce2000060f8d49f00006136afac000061751316000061b4244a000061f3c34500006233aa150000627501c0000062b6a532000062f86eca0000633a85320000637dae0f000063c126fc00006404c83800006448baa40000648dcf51000064d3b95100006519ce99000065603b15000065a6d37c000065ee4aba00006635ef330000667ea7d1000066c84cfb00006713479a0000675ea611000067aacf5d000067f75faf000068448c99000068928e3c000068e0fbf7000069300e0b0000697fc72e000069d0636600006a2222ae00006a74d0ca00006ac8b13500006b1d8d2200006b73299800006bc9485000006c20f74600006c78ea5c00006cd1ac5300006d2b410000006d85645700006ddfcfad00006e3ba9d800006e994bde00006ef73b9500006f55c83800006fb5441d00007015b409000070767664000070d8335f0000713af01b0000719f62e800007204e3ec0000726ac045000072d1b28400007339c0a7000073a3b5c70000740ed7bc0000747da99a000074ece8610000755ec68f000075d200750000764626cf000076bc31a20000773334a9000077ac348800007828505b000078a57eab000079233802000079a20b0f00007a23209600007aa5f5af00007b29fbf500007bafd69100007c36503000007cbffb8400007d4a4f1300007dd8047000007e688d8a00007efa8b7300007f8f89fa00008026de08000080bfcaf50000815b2d9f000081f91a9f0000829a8c8b0000833ebcf5000083e4cf1e0000848bd65100008537d255000085e6ec710000869dc24100008756ee39000088114b0a000088ce157800008993e53400008a60b25400008b2ef49d00008c00316300008cd6101800008dad85df00008e89e60100008f6b6b3e00009052548e00009142d2b500009235540e0000932e14100000942b2c630000952a7f910000962e672f0000974116d00000986456d30000998a8bca00009ab6d9ba00009be64cac00009d26837d00009e6a4e3a00009fb953ca0000a11462bf0000a277f6000000a3e920000000a568f5350000a6edf15b0000a88ee98b0000aa35f80a0000abf066f50000adb8c5360000afb9ae020000b1cd69540000b3eb15030000b61dc9d90000b85ba3380000bab1268a0000bd3c5f5f0000bff6abbc0000c2d453750000c5ee48170000c91e9a260000cc7fa8820000d035cd430000d40c27550000d851b7120000dd22e1540000e266c21f000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x40032f76d42b400329fb2cce4003247fd9cf40031f04f3704003198a5e65400314101d0440030e9613c74003091cd0a1400303a3e29a4002fe2b492a4002f8b2e8fe4002f33afc194002edc3a2fa4002e84cbea84002e2d615804002dd609b2d4002d7eb5a684002d2763a994002cd0155844002c78d49ce4002c2197d534002bca5d2e14002b732643c4002b1bfd6d84002ac4dead54002a6dc20614002a16a953740029bf92dc6400296886ada40029117c8b740028ba7ef7f40028638c20f400280ca868340027b5c927a400275ef28ad4002708208aa40026b1553ee400265a92d424002603d519240025ad1e26540025566e2ac40024ffc78cd40024a92cadd40024529b5d940023fc1652c40023a59af15400234f2709940022f8b828140022a25885f400224bfb73c40021f5a616b400219f5870040021491000e40020f2ca437400209c91c064002046696f04001ff043d194001f9a23ad14001f440be6f4001eedfc6334001e97efd104001e41ebbb94001debf01e54001d9602fe64001d401eb164001cea3d6944001c94652634001c3e95e514001be8d5c564001b931f14e4001b3d84d2d4001ae7edbd64001a926a5444001a3cf11a940019e77e75b400199219655400193cbb39640018e76b0c840018923074a400183cfd01940017e7cd3024001792a4c26400173d8b30f40016e87d0694001693765b9400163e7b72640015e9847944001594a14cb400153fc229440014eaf73d540014963cfc240014418b4be40013eceaa094001398572de4001343cca1a40012ef4f85f400129ae02a84001246834ec40011f2349f2400119def9614001149af62840010f587ec940010a16fa0c400104d7ba6c4000ff9926c94000fa5ae8834000f51d58844000efe240234000eaa8faed4000e570177b4000e037f4464000db00faa34000d5ca65114000d094ff7b4000cb60cf584000c62dde884000c0fd13054000bbccb6474000b69db2464000b16f98754000ac41f4184000a7153de84000a1eb746540009cc4c0a14000979e93c1400092797c1b40008d54f20a400088333ec740008312203e40007df2cdcb400078d555c2400073b9264a40006e9ef19b40006986cbe24000646f59e440005f5b91ba40005a488adf40005537e1af40005028da7840004b1ffab640004619031640004113042d40003c0f08644000370c15184000320b412840002d0ef80b400028165c34400023205c4640001e2e847e4000193e25a340001450d56440000f68751140000a81d75c400005a0e23d400000c641413ffffbf05178400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x40032f76f2f1400329fb4e464003247ffaa240031f0513b94003198a7f37400314103f9140030e9636534003091cf00d400303a401614002fe2b66004002f8b305f04002f33b1a034002edc3bebc4002e84cda864002e2d6304b4002dd60b37f4002d7eb74e04002d27653904002cd0172214002c78d683f4002c2199d0e4002bca5f0c84002b732855c4002b1bff8134002ac4e0dc74002a6dc43534002a16abad640029bf95141400296888ec340029117eb8e40028ba8119640028638e39c400280caa93e40027b5cb490400275ef4c0b4002708228ef40026b15738f400265a94f584002603d714e40025ad2031740025567032740024ffc970b40024a92e95640024529d65840023fc1841240023a59cef0400234f290e140022f8ba29340022a25a70e400224bfd2bb40021f5a7c99400219f5a264400214911a4740020f2cbbc8400209c932a240020466acd64001ff0452774001f9a252184001f440d52e4001eedfdea44001e97f12f64001e41eced24001debf13ea4001d96043bc4001d401fe2e4001cea3e9244001c94661414001c3e96c7c4001be8d6c164001b931fe424001b3d85b564001ae7eec774001a926b7af4001a3cf233c40019e77f9cb40019921aa8e400193cbca8b40018e76ca42400189231e75400183cfe8bc40017e7ced1d4001792a6535400173d8ccfb40016e87e7e5400169377f32400163e7d03440015e985f2a4001594a2aeb400153fc373e40014eaf893940014963e64c40014418c91b40013ecec1874001398589444001343cdf9040012ef50d6a400129ae169f400124684a1240011f235e5e400119df0d2d4001149b093840010f58913a40010a17097d400104d7cb1f4000ff9938004000fa5afa734000f51d6cd44000efe252b34000eaa90ff54000e5702a894000e03809134000db010c7c4000d5ca74b94000d0950e024000cb60de844000c62dee7d4000c0fd23aa4000bbccc8a94000b69dc29c4000b16fa7134000ac4203f04000a7154f484000a1eb85ab40009cc4d0134000979ea49f400092798ecc40008d55053d4000883350254000831230b240007df2def5400078d569be400073b93b2f40006e9f04f240006986dcaf4000646f68c740005f5b9f1440005a4899a840005537eff940005028e84140004b200866400046190f30400041130ffa40003c0f13034000370c1f0c4000320b4c0040002d0f029d40002816687240002320661040001e2e8f694000193e2fb940001450dc9a40000f687e3340000a81df0b400005a0e7b5400000c645853ffffbf0544e400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.counts_at_baseCertificate : PLift (∀ a : Fin 49, a.val.Coprime 49 → counts a.val=wheelStage49.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable49Details.counts_at_base : ∀ a : Fin 49, a.val.Coprime 49 → counts a.val=wheelStage49.count a.val (10^9) := SourceBucketTable49Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density49*fixedSlope (divisorRep i.val) ∧
    density49*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density49 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable49Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density49*fixedSlope (divisorRep i.val) ∧
    density49*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable49Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 1 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 1 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 1 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 1 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 1 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 2 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 2 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 2 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 2 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 2 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds3Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 3 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 3 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 3 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds3 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 3 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 3 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds3Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 4 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 4 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 4 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 4 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 4 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds5Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 5 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 5 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 5 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds5 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 5 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 5 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds5Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds6Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 6 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 6 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 6 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds6 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 6 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 6 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds6Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 8 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 8 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 8 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 8 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 8 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds9Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 9 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 9 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 9 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds9 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 9 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 9 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds9Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds10Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 10 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 10 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 10 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds10 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 10 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 10 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds10Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds11Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 11 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 11 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 11 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds11 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 11 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 11 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds12Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 12 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 12 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 12 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds12 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 12 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 12 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds12Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds13Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 13 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 13 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 13 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds13 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 13 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 13 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds13Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds15Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 15 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 15 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 15 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds15 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 15 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 15 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds15Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds16Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 16 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 16 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 16 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds16 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 16 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 16 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds17Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 17 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 17 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 17 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds17 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 17 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 17 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds17Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds18Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 18 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 18 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 18 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds18 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 18 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 18 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds18Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds19Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 19 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 19 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 19 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds19 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 19 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 19 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds19Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds20Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 20 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 20 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 20 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds20 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 20 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 20 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds20Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds22Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 22 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 22 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 22 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds22 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 22 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 22 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds22Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds23Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 23 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 23 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 23 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds23 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 23 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 23 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds23Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds24Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 24 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 24 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 24 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds24 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 24 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 24 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds24Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds25Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 25 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 25 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 25 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds25 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 25 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 25 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds25Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds26Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 26 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 26 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 26 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds26 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 26 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 26 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds26Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds27Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 27 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 27 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 27 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds27 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 27 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 27 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds27Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds29Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 29 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 29 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 29 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds29 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 29 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 29 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds29Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds30Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 30 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 30 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 30 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds30 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 30 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 30 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds30Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds31Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 31 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 31 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 31 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds31 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 31 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 31 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds31Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds32Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 32 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 32 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 32 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds32 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 32 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 32 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds32Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds33Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 33 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 33 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 33 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds33 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 33 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 33 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds33Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds34Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 34 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 34 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 34 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds34 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 34 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 34 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds34Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds36Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 36 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 36 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 36 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds36 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 36 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 36 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds36Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds37Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 37 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 37 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 37 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds37 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 37 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 37 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds37Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds38Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 38 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 38 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 38 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds38 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 38 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 38 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds38Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds39Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 39 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 39 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 39 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds39 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 39 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 39 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds39Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds40Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 40 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 40 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 40 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds40 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 40 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 40 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds40Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds41Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 41 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 41 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 41 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds41 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 41 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 41 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds41Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds43Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 43 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 43 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 43 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds43 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 43 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 43 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds43Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds44Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 44 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 44 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 44 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds44 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 44 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 44 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds44Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds45Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 45 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 45 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 45 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds45 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 45 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 45 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds45Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds46Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 46 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 46 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 46 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds46 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 46 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 46 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds46Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds47Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 47 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 47 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 47 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds47 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 47 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 47 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds47Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable49Details.bounds48Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 48 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 48 (divisorRep i.val) counts density49 ≤ offsetHigh i.val) :=
  ⟨checkOffset 49 48 counts density49 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable49Details.bounds48 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 49 48 (divisorRep i.val) counts density49 ∧
    storedOffset true 49 48 (divisorRep i.val) counts density49 ≤ offsetHigh i.val := SourceBucketTable49Details.bounds48Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 49) (hc : a.Coprime 49) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density49*fixedSlope b ∧ density49*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 49 a b wheelStage49.count density49 ∧
    fixedOffset true 49 a b wheelStage49.count density49 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 49, r.val.Coprime 49 → offsetLow i.val ≤ storedOffset false 49 r.val (divisorRep i.val) counts density49 ∧
      storedOffset true 49 r.val (divisorRep i.val) counts density49 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 49) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact bounds3 i
    · exact bounds4 i
    · exact bounds5 i
    · exact bounds6 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 7 49) h)
    · exact bounds8 i
    · exact bounds9 i
    · exact bounds10 i
    · exact bounds11 i
    · exact bounds12 i
    · exact bounds13 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 14 49) h)
    · exact bounds15 i
    · exact bounds16 i
    · exact bounds17 i
    · exact bounds18 i
    · exact bounds19 i
    · exact bounds20 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 21 49) h)
    · exact bounds22 i
    · exact bounds23 i
    · exact bounds24 i
    · exact bounds25 i
    · exact bounds26 i
    · exact bounds27 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 28 49) h)
    · exact bounds29 i
    · exact bounds30 i
    · exact bounds31 i
    · exact bounds32 i
    · exact bounds33 i
    · exact bounds34 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 35 49) h)
    · exact bounds36 i
    · exact bounds37 i
    · exact bounds38 i
    · exact bounds39 i
    · exact bounds40 i
    · exact bounds41 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 42 49) h)
    · exact bounds43 i
    · exact bounds44 i
    · exact bounds45 i
    · exact bounds46 i
    · exact bounds47 i
    · exact bounds48 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 49 a (divisorRep i.val) counts density49=fixedOffset u 49 a b wheelStage49.count density49 := by
    rw [← storedOffset_rep u 49 a b counts density49 hb]
    exact storedOffset_eq u density49 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket49

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T0 : AtomSource grid49 6 0 :=
  storeProjection grid49 CommonBands.hb0k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 0 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T64 : AtomSource grid49 6 64 :=
  storeProjection grid49 CommonBands.hb128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 64 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T128 : AtomSource grid49 6 128 :=
  storeProjection grid49 CommonBands.hb256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T192 : AtomSource grid49 6 192 :=
  storeProjection grid49 CommonBands.hb384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T256 : AtomSource grid49 6 256 :=
  storeProjection grid49 CommonBands.hb512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T320 : AtomSource grid49 6 320 :=
  storeProjection grid49 CommonBands.hb640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T384 : AtomSource grid49 6 384 :=
  storeProjection grid49 CommonBands.hb768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T448 : AtomSource grid49 6 448 :=
  storeProjection grid49 CommonBands.hb896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 448 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T512 : AtomSource grid49 6 512 :=
  storeProjection grid49 CommonBands.hb1024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T576 : AtomSource grid49 6 576 :=
  storeProjection grid49 CommonBands.hb1152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T640 : AtomSource grid49 6 640 :=
  storeProjection grid49 CommonBands.hb1280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T704 : AtomSource grid49 6 704 :=
  storeProjection grid49 CommonBands.hb1408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T768 : AtomSource grid49 6 768 :=
  storeProjection grid49 CommonBands.hb1536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T832 : AtomSource grid49 6 832 :=
  storeProjection grid49 CommonBands.hb1664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T896 : AtomSource grid49 6 896 :=
  storeProjection grid49 CommonBands.hb1792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T960 : AtomSource grid49 6 960 :=
  storeProjection grid49 CommonBands.hb1920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5120 : AtomSource grid49 6 5120 :=
  storeProjection grid49 CommonBands.hb10240k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5184 : AtomSource grid49 6 5184 :=
  storeProjection grid49 CommonBands.hb10368k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5248 : AtomSource grid49 6 5248 :=
  storeProjection grid49 CommonBands.hb10496k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5312 : AtomSource grid49 6 5312 :=
  storeProjection grid49 CommonBands.hb10624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5376 : AtomSource grid49 6 5376 :=
  storeProjection grid49 CommonBands.hb10752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5440 : AtomSource grid49 6 5440 :=
  storeProjection grid49 CommonBands.hb10880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5504 : AtomSource grid49 6 5504 :=
  storeProjection grid49 CommonBands.hb11008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5568 : AtomSource grid49 6 5568 :=
  storeProjection grid49 CommonBands.hb11136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5568 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5632 : AtomSource grid49 6 5632 :=
  storeProjection grid49 CommonBands.hb11264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5696 : AtomSource grid49 6 5696 :=
  storeProjection grid49 CommonBands.hb11392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5760 : AtomSource grid49 6 5760 :=
  storeProjection grid49 CommonBands.hb11520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5760 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5824 : AtomSource grid49 6 5824 :=
  storeProjection grid49 CommonBands.hb11648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5888 : AtomSource grid49 6 5888 :=
  storeProjection grid49 CommonBands.hb11776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T5952 : AtomSource grid49 6 5952 :=
  storeProjection grid49 CommonBands.hb11904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6016 : AtomSource grid49 6 6016 :=
  storeProjection grid49 CommonBands.hb12032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6080 : AtomSource grid49 6 6080 :=
  storeProjection grid49 CommonBands.hb12160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6080 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6144 : AtomSource grid49 6 6144 :=
  storeProjection grid49 CommonBands.hb12288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6208 : AtomSource grid49 6 6208 :=
  storeProjection grid49 CommonBands.hb12416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6272 : AtomSource grid49 6 6272 :=
  storeProjection grid49 CommonBands.hb12544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6336 : AtomSource grid49 6 6336 :=
  storeProjection grid49 CommonBands.hb12672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6400 : AtomSource grid49 6 6400 :=
  storeProjection grid49 CommonBands.hb12800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6464 : AtomSource grid49 6 6464 :=
  storeProjection grid49 CommonBands.hb12928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6528 : AtomSource grid49 6 6528 :=
  storeProjection grid49 CommonBands.hb13056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T6592 : AtomSource grid49 6 6592 :=
  storeProjection grid49 CommonBands.hb13184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6592 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T7680 : AtomSource grid49 6 7680 :=
  storeProjection grid49 CommonBands.hb15360k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T7744 : AtomSource grid49 6 7744 :=
  storeProjection grid49 CommonBands.hb15488k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7744 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T7808 : AtomSource grid49 6 7808 :=
  storeProjection grid49 CommonBands.hb15616k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T7872 : AtomSource grid49 6 7872 :=
  storeProjection grid49 CommonBands.hb15744k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T7936 : AtomSource grid49 6 7936 :=
  storeProjection grid49 CommonBands.hb15872k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8000 : AtomSource grid49 6 8000 :=
  storeProjection grid49 CommonBands.hb16000k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8000 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8064 : AtomSource grid49 6 8064 :=
  storeProjection grid49 CommonBands.hb16128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8128 : AtomSource grid49 6 8128 :=
  storeProjection grid49 CommonBands.hb16256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8128 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8192 : AtomSource grid49 6 8192 :=
  storeProjection grid49 CommonBands.hb16384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8256 : AtomSource grid49 6 8256 :=
  storeProjection grid49 CommonBands.hb16512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8320 : AtomSource grid49 6 8320 :=
  storeProjection grid49 CommonBands.hb16640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8384 : AtomSource grid49 6 8384 :=
  storeProjection grid49 CommonBands.hb16768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8448 : AtomSource grid49 6 8448 :=
  storeProjection grid49 CommonBands.hb16896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8448 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8512 : AtomSource grid49 6 8512 :=
  storeProjection grid49 CommonBands.hb17024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8576 : AtomSource grid49 6 8576 :=
  storeProjection grid49 CommonBands.hb17152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8640 : AtomSource grid49 6 8640 :=
  storeProjection grid49 CommonBands.hb17280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8640 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8704 : AtomSource grid49 6 8704 :=
  storeProjection grid49 CommonBands.hb17408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8768 : AtomSource grid49 6 8768 :=
  storeProjection grid49 CommonBands.hb17536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8832 : AtomSource grid49 6 8832 :=
  storeProjection grid49 CommonBands.hb17664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8896 : AtomSource grid49 6 8896 :=
  storeProjection grid49 CommonBands.hb17792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T8960 : AtomSource grid49 6 8960 :=
  storeProjection grid49 CommonBands.hb17920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8960 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9024 : AtomSource grid49 6 9024 :=
  storeProjection grid49 CommonBands.hb18048k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9088 : AtomSource grid49 6 9088 :=
  storeProjection grid49 CommonBands.hb18176k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9088 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9152 : AtomSource grid49 6 9152 :=
  storeProjection grid49 CommonBands.hb18304k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9152 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9216 : AtomSource grid49 6 9216 :=
  storeProjection grid49 CommonBands.hb18432k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9280 : AtomSource grid49 6 9280 :=
  storeProjection grid49 CommonBands.hb18560k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9344 : AtomSource grid49 6 9344 :=
  storeProjection grid49 CommonBands.hb18688k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9408 : AtomSource grid49 6 9408 :=
  storeProjection grid49 CommonBands.hb18816k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9408 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9472 : AtomSource grid49 6 9472 :=
  storeProjection grid49 CommonBands.hb18944k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9472 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9536 : AtomSource grid49 6 9536 :=
  storeProjection grid49 CommonBands.hb19072k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9536 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9600 : AtomSource grid49 6 9600 :=
  storeProjection grid49 CommonBands.hb19200k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9600 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9664 : AtomSource grid49 6 9664 :=
  storeProjection grid49 CommonBands.hb19328k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9664 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9728 : AtomSource grid49 6 9728 :=
  storeProjection grid49 CommonBands.hb19456k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9728 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9792 : AtomSource grid49 6 9792 :=
  storeProjection grid49 CommonBands.hb19584k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9792 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9856 : AtomSource grid49 6 9856 :=
  storeProjection grid49 CommonBands.hb19712k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9856 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9920 : AtomSource grid49 6 9920 :=
  storeProjection grid49 CommonBands.hb19840k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9920 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T9984 : AtomSource grid49 6 9984 :=
  storeProjection grid49 CommonBands.hb19968k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9984 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10048 : AtomSource grid49 6 10048 :=
  storeProjection grid49 CommonBands.hb20096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10112 : AtomSource grid49 6 10112 :=
  storeProjection grid49 CommonBands.hb20224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10176 : AtomSource grid49 6 10176 :=
  storeProjection grid49 CommonBands.hb20352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10176 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10240 : AtomSource grid49 6 10240 :=
  storeProjection grid49 CommonBands.hb20480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10304 : AtomSource grid49 6 10304 :=
  storeProjection grid49 CommonBands.hb20608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10368 : AtomSource grid49 6 10368 :=
  storeProjection grid49 CommonBands.hb20736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10432 : AtomSource grid49 6 10432 :=
  storeProjection grid49 CommonBands.hb20864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10496 : AtomSource grid49 6 10496 :=
  storeProjection grid49 CommonBands.hb20992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10560 : AtomSource grid49 6 10560 :=
  storeProjection grid49 CommonBands.hb21120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10624 : AtomSource grid49 6 10624 :=
  storeProjection grid49 CommonBands.hb21248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T10688 : AtomSource grid49 6 10688 :=
  storeProjection grid49 CommonBands.hb21376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10688 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11264 : AtomSource grid49 6 11264 :=
  storeProjection grid49 CommonBands.hb22528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11328 : AtomSource grid49 6 11328 :=
  storeProjection grid49 CommonBands.hb22656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11392 : AtomSource grid49 6 11392 :=
  storeProjection grid49 CommonBands.hb22784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11456 : AtomSource grid49 6 11456 :=
  storeProjection grid49 CommonBands.hb22912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11520 : AtomSource grid49 6 11520 :=
  storeProjection grid49 CommonBands.hb23040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11520 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11584 : AtomSource grid49 6 11584 :=
  storeProjection grid49 CommonBands.hb23168k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11584 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11648 : AtomSource grid49 6 11648 :=
  storeProjection grid49 CommonBands.hb23296k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11648 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11712 : AtomSource grid49 6 11712 :=
  storeProjection grid49 CommonBands.hb23424k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11712 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11776 : AtomSource grid49 6 11776 :=
  storeProjection grid49 CommonBands.hb23552k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11776 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11840 : AtomSource grid49 6 11840 :=
  storeProjection grid49 CommonBands.hb23680k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11840 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11904 : AtomSource grid49 6 11904 :=
  storeProjection grid49 CommonBands.hb23808k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11904 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T11968 : AtomSource grid49 6 11968 :=
  storeProjection grid49 CommonBands.hb23936k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11968 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12032 : AtomSource grid49 6 12032 :=
  storeProjection grid49 CommonBands.hb24064k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12096 : AtomSource grid49 6 12096 :=
  storeProjection grid49 CommonBands.hb24192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12160 : AtomSource grid49 6 12160 :=
  storeProjection grid49 CommonBands.hb24320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12224 : AtomSource grid49 6 12224 :=
  storeProjection grid49 CommonBands.hb24448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12288 : AtomSource grid49 6 12288 :=
  storeProjection grid49 CommonBands.hb24576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12352 : AtomSource grid49 6 12352 :=
  storeProjection grid49 CommonBands.hb24704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12416 : AtomSource grid49 6 12416 :=
  storeProjection grid49 CommonBands.hb24832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12480 : AtomSource grid49 6 12480 :=
  storeProjection grid49 CommonBands.hb24960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12544 : AtomSource grid49 6 12544 :=
  storeProjection grid49 CommonBands.hb25088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12608 : AtomSource grid49 6 12608 :=
  storeProjection grid49 CommonBands.hb25216k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12672 : AtomSource grid49 6 12672 :=
  storeProjection grid49 CommonBands.hb25344k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T12736 : AtomSource grid49 6 12736 :=
  storeProjection grid49 CommonBands.hb25472k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12736 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13312 : AtomSource grid49 6 13312 :=
  storeProjection grid49 CommonBands.hb26624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13376 : AtomSource grid49 6 13376 :=
  storeProjection grid49 CommonBands.hb26752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13440 : AtomSource grid49 6 13440 :=
  storeProjection grid49 CommonBands.hb26880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13504 : AtomSource grid49 6 13504 :=
  storeProjection grid49 CommonBands.hb27008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13568 : AtomSource grid49 6 13568 :=
  storeProjection grid49 CommonBands.hb27136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13568 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13632 : AtomSource grid49 6 13632 :=
  storeProjection grid49 CommonBands.hb27264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13696 : AtomSource grid49 6 13696 :=
  storeProjection grid49 CommonBands.hb27392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13760 : AtomSource grid49 6 13760 :=
  storeProjection grid49 CommonBands.hb27520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13760 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13824 : AtomSource grid49 6 13824 :=
  storeProjection grid49 CommonBands.hb27648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13888 : AtomSource grid49 6 13888 :=
  storeProjection grid49 CommonBands.hb27776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T13952 : AtomSource grid49 6 13952 :=
  storeProjection grid49 CommonBands.hb27904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14016 : AtomSource grid49 6 14016 :=
  storeProjection grid49 CommonBands.hb28032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14080 : AtomSource grid49 6 14080 :=
  storeProjection grid49 CommonBands.hb28160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14080 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14144 : AtomSource grid49 6 14144 :=
  storeProjection grid49 CommonBands.hb28288k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14208 : AtomSource grid49 6 14208 :=
  storeProjection grid49 CommonBands.hb28416k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14272 : AtomSource grid49 6 14272 :=
  storeProjection grid49 CommonBands.hb28544k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14272 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14336 : AtomSource grid49 6 14336 :=
  storeProjection grid49 CommonBands.hb28672k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14400 : AtomSource grid49 6 14400 :=
  storeProjection grid49 CommonBands.hb28800k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14400 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14464 : AtomSource grid49 6 14464 :=
  storeProjection grid49 CommonBands.hb28928k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14528 : AtomSource grid49 6 14528 :=
  storeProjection grid49 CommonBands.hb29056k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14592 : AtomSource grid49 6 14592 :=
  storeProjection grid49 CommonBands.hb29184k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14656 : AtomSource grid49 6 14656 :=
  storeProjection grid49 CommonBands.hb29312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14720 : AtomSource grid49 6 14720 :=
  storeProjection grid49 CommonBands.hb29440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T14784 : AtomSource grid49 6 14784 :=
  storeProjection grid49 CommonBands.hb29568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14784 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T15360 : AtomSource grid49 6 15360 :=
  storeProjection grid49 CommonBands.hb30720k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T15424 : AtomSource grid49 6 15424 :=
  storeProjection grid49 CommonBands.hb30848k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15424 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T15488 : AtomSource grid49 6 15488 :=
  storeProjection grid49 CommonBands.hb30976k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15488 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T15552 : AtomSource grid49 6 15552 :=
  storeProjection grid49 CommonBands.hb31104k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15552 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T15616 : AtomSource grid49 6 15616 :=
  storeProjection grid49 CommonBands.hb31232k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15616 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T15680 : AtomSource grid49 5 15680 :=
  storeProjection grid49 CommonBands.hb31360k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T15712 : AtomSource grid49 5 15712 :=
  storeProjection grid49 CommonBands.hb31424k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15712 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T15744 : AtomSource grid49 5 15744 :=
  storeProjection grid49 CommonBands.hb31488k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15744 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16464 : AtomSource grid49 4 16464 :=
  storeProjection grid49 CommonBands.hb32928k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16464 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16480 : AtomSource grid49 4 16480 :=
  storeProjection grid49 CommonBands.hb32960k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16496 : AtomSource grid49 4 16496 :=
  storeProjection grid49 CommonBands.hb32992k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16512 : AtomSource grid49 4 16512 :=
  storeProjection grid49 CommonBands.hb33024k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16528 : AtomSource grid49 4 16528 :=
  storeProjection grid49 CommonBands.hb33056k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16528 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16544 : AtomSource grid49 4 16544 :=
  storeProjection grid49 CommonBands.hb33088k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16544 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16560 : AtomSource grid49 4 16560 :=
  storeProjection grid49 CommonBands.hb33120k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16576 : AtomSource grid49 4 16576 :=
  storeProjection grid49 CommonBands.hb33152k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16576 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16592 : AtomSource grid49 4 16592 :=
  storeProjection grid49 CommonBands.hb33184k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16608 : AtomSource grid49 4 16608 :=
  storeProjection grid49 CommonBands.hb33216k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16624 : AtomSource grid49 4 16624 :=
  storeProjection grid49 CommonBands.hb33248k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16640 : AtomSource grid49 4 16640 :=
  storeProjection grid49 CommonBands.hb33280k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16656 : AtomSource grid49 4 16656 :=
  storeProjection grid49 CommonBands.hb33312k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16672 : AtomSource grid49 4 16672 :=
  storeProjection grid49 CommonBands.hb33344k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16688 : AtomSource grid49 4 16688 :=
  storeProjection grid49 CommonBands.hb33376k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16688 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16704 : AtomSource grid49 4 16704 :=
  storeProjection grid49 CommonBands.hb33408k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16704 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16976 : AtomSource grid49 4 16976 :=
  storeProjection grid49 CommonBands.hb33952k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T16992 : AtomSource grid49 4 16992 :=
  storeProjection grid49 CommonBands.hb33984k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17008 : AtomSource grid49 4 17008 :=
  storeProjection grid49 CommonBands.hb34016k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17024 : AtomSource grid49 4 17024 :=
  storeProjection grid49 CommonBands.hb34048k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17040 : AtomSource grid49 4 17040 :=
  storeProjection grid49 CommonBands.hb34080k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17056 : AtomSource grid49 4 17056 :=
  storeProjection grid49 CommonBands.hb34112k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17056 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17072 : AtomSource grid49 4 17072 :=
  storeProjection grid49 CommonBands.hb34144k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17088 : AtomSource grid49 4 17088 :=
  storeProjection grid49 CommonBands.hb34176k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17088 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17104 : AtomSource grid49 3 17104 :=
  storeProjection grid49 CommonBands.hb34208k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17112 : AtomSource grid49 3 17112 :=
  storeProjection grid49 CommonBands.hb34224k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17120 : AtomSource grid49 3 17120 :=
  storeProjection grid49 CommonBands.hb34240k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17128 : AtomSource grid49 3 17128 :=
  storeProjection grid49 CommonBands.hb34256k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17136 : AtomSource grid49 3 17136 :=
  storeProjection grid49 CommonBands.hb34272k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17144 : AtomSource grid49 3 17144 :=
  storeProjection grid49 CommonBands.hb34288k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17144 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17152 : AtomSource grid49 3 17152 :=
  storeProjection grid49 CommonBands.hb34304k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17152 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17160 : AtomSource grid49 3 17160 :=
  storeProjection grid49 CommonBands.hb34320k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17160 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T2048 : AtomSource grid49 6 2048 :=
  storeProjection grid49 CommonBands.hb4096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T2112 : AtomSource grid49 6 2112 :=
  storeProjection grid49 CommonBands.hb4224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T2176 : AtomSource grid49 6 2176 :=
  storeProjection grid49 CommonBands.hb4352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T2240 : AtomSource grid49 6 2240 :=
  storeProjection grid49 CommonBands.hb4480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T2304 : AtomSource grid49 6 2304 :=
  storeProjection grid49 CommonBands.hb4608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T2368 : AtomSource grid49 6 2368 :=
  storeProjection grid49 CommonBands.hb4736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T2432 : AtomSource grid49 6 2432 :=
  storeProjection grid49 CommonBands.hb4864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T2496 : AtomSource grid49 6 2496 :=
  storeProjection grid49 CommonBands.hb4992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2496 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17168 : AtomSource grid49 3 17168 :=
  storeProjection grid49 CommonBands.hb34336k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17176 : AtomSource grid49 3 17176 :=
  storeProjection grid49 CommonBands.hb34352k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17184 : AtomSource grid49 3 17184 :=
  storeProjection grid49 CommonBands.hb34368k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17192 : AtomSource grid49 3 17192 :=
  storeProjection grid49 CommonBands.hb34384k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17200 : AtomSource grid49 3 17200 :=
  storeProjection grid49 CommonBands.hb34400k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17208 : AtomSource grid49 3 17208 :=
  storeProjection grid49 CommonBands.hb34416k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17208 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17216 : AtomSource grid49 3 17216 :=
  storeProjection grid49 CommonBands.hb34432k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17224 : AtomSource grid49 3 17224 :=
  storeProjection grid49 CommonBands.hb34448k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17224 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17232 : AtomSource grid49 3 17232 :=
  storeProjection grid49 CommonBands.hb34464k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17240 : AtomSource grid49 3 17240 :=
  storeProjection grid49 CommonBands.hb34480k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17248 : AtomSource grid49 3 17248 :=
  storeProjection grid49 CommonBands.hb34496k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17256 : AtomSource grid49 3 17256 :=
  storeProjection grid49 CommonBands.hb34512k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17264 : AtomSource grid49 3 17264 :=
  storeProjection grid49 CommonBands.hb34528k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17272 : AtomSource grid49 3 17272 :=
  storeProjection grid49 CommonBands.hb34544k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17272 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17280 : AtomSource grid49 3 17280 :=
  storeProjection grid49 CommonBands.hb34560k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17288 : AtomSource grid49 3 17288 :=
  storeProjection grid49 CommonBands.hb34576k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17288 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17360 : AtomSource grid49 3 17360 :=
  storeProjection grid49 CommonBands.hb34720k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T17368 : AtomSource grid49 1 17368 :=
  storeProjection grid49 CommonBands.hb34736k2 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17368 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T3072 : AtomSource grid49 6 3072 :=
  storeProjection grid49 CommonBands.hb6144k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T3136 : AtomSource grid49 6 3136 :=
  storeProjection grid49 CommonBands.hb6272k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3136 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T3200 : AtomSource grid49 6 3200 :=
  storeProjection grid49 CommonBands.hb6400k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3200 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T3264 : AtomSource grid49 6 3264 :=
  storeProjection grid49 CommonBands.hb6528k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3264 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T3328 : AtomSource grid49 6 3328 :=
  storeProjection grid49 CommonBands.hb6656k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T3392 : AtomSource grid49 6 3392 :=
  storeProjection grid49 CommonBands.hb6784k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3392 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T3456 : AtomSource grid49 6 3456 :=
  storeProjection grid49 CommonBands.hb6912k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3456 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T3520 : AtomSource grid49 6 3520 :=
  storeProjection grid49 CommonBands.hb7040k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 3520 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T4096 : AtomSource grid49 6 4096 :=
  storeProjection grid49 CommonBands.hb8192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T4160 : AtomSource grid49 6 4160 :=
  storeProjection grid49 CommonBands.hb8320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T4224 : AtomSource grid49 6 4224 :=
  storeProjection grid49 CommonBands.hb8448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T4288 : AtomSource grid49 6 4288 :=
  storeProjection grid49 CommonBands.hb8576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T4352 : AtomSource grid49 6 4352 :=
  storeProjection grid49 CommonBands.hb8704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T4416 : AtomSource grid49 6 4416 :=
  storeProjection grid49 CommonBands.hb8832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T4480 : AtomSource grid49 6 4480 :=
  storeProjection grid49 CommonBands.hb8960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published49T4544 : AtomSource grid49 6 4544 :=
  storeProjection grid49 CommonBands.hb9088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4544 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceUniformTable49Details
end SourceUniformTable49Details
open SourceUniformTable49Details

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceUniformTable49Details.uniformBounds49 : UniformTable 49 wheelStage49.count density49 289 :=
  UniformTable.ofBounds Bucket49.coefficient Bucket49.offsetLow Bucket49.offsetHigh
    Bucket49.lookup (by decide +kernel) (by decide +kernel)

def uniformTable49 : UniformTable 49 wheelStage49.count density49 289 where
  slope := rawSlope Bucket49.coefficient
  low k := ⌊Bucket49.offsetLow k⌋
  high k := ⌈Bucket49.offsetHigh k⌉
  lookup := uniformBounds49.lookup
  leading := uniformBounds49.leading

theorem uniform_density49 : Density.ErrorBound 49 LogShort.wheel (density49:ℝ) ((653663680/2263261:ℚ):ℝ) := by
  convert wheel_density49 using 2 <;> norm_num [density49]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def uniformParameters49 : IntegerParameters := ⟨0x40032f76f2f240032f76d42ab01e00005edeb06d400329fb4e47400329fb2ccdaefd00005f18d2844003247ffaa34003247fd9ceaddc00005f534eb540031f0513ba40031f04f36facbb00005f8e44bf4003198a7f384003198a5e64ab9a00005fc9977c400314103f92400314101d03aa7900006005481040030e96365440030e9613c6a9580000604137da4003091cf00e4003091cd0a0a8370000607e090c400303a40162400303a3e299a716000060bb3ce24002fe2b66014002fe2b4929a5f5000060f8d49f4002f8b305f14002f8b2e8fda4d400006136afac4002f33b1a044002f33afc18a3b30000617513164002edc3bebd4002edc3a2f9a292000061b4244a4002e84cda874002e84cbea7a171000061f3c3454002e2d6304c4002e2d6157fa05000006233aa154002dd60b3804002dd609b2c9f2f0000627501c04002d7eb74e14002d7eb5a679e0e000062b6a5324002d27653914002d2763a989ced000062f86eca4002cd0172224002cd0155839bcc0000633a85324002c78d68404002c78d49cd9aab0000637dae0f4002c2199d0f4002c2197d52998a000063c126fc4002bca5f0c94002bca5d2e0986900006404c8384002b732855d4002b732643b974800006448baa44002b1bff8144002b1bfd6d796270000648dcf514002ac4e0dc84002ac4dead49506000064d3b9514002a6dc43544002a6dc206093e500006519ce994002a16abad74002a16a953692c4000065603b1540029bf9514240029bf92dc591a3000065a6d37c400296888ec4400296886ad99082000065ee4aba40029117eb8f40029117c8b68f6100006635ef3340028ba8119740028ba7ef7e8e400000667ea7d140028638e39d40028638c20e8d1f000066c84cfb400280caa93f400280ca86828bfe00006713479a40027b5cb49140027b5c92798add0000675ea611400275ef4c0c400275ef28ac89bc000067aacf5d4002708228f04002708208a9889b000067f75faf40026b15739040026b1553ed877a000068448c99400265a94f59400265a92d418659000068928e3c4002603d714f4002603d51918538000068e0fbf740025ad2031840025ad1e2648417000069300e0b40025567032840025566e2ab82f60000697fc72e40024ffc970c40024ffc78cc81d5000069d0636640024a92e95740024a92cadc80b400006a2222ae40024529d65940024529b5d87f9300006a74d0ca40023fc1841340023fc1652b7e7200006ac8b13540023a59cef140023a59af147d5100006b1d8d22400234f290e2400234f270987c3000006b73299840022f8ba29440022f8b82807b0f00006bc9485040022a25a70f40022a25885e79ee00006c20f746400224bfd2bc400224bfb73b78cd00006c78ea5c40021f5a7c9a40021f5a616a77ac00006cd1ac53400219f5a265400219f586ff768b00006d2b4100400214911a4840021491000d756a00006d85645740020f2cbbc940020f2ca436744900006ddfcfad400209c932a3400209c91c05732800006e3ba9d840020466acd74002046696ef720700006e994bde4001ff0452784001ff043d1870e600006ef73b954001f9a252194001f9a23ad06fc500006f55c8384001f440d52f4001f440be6e6ea400006fb5441d4001eedfdea54001eedfc6326d8300007015b4094001e97f12f74001e97efd0f6c620000707676644001e41eced34001e41ebbb86b41000070d8335f4001debf13eb4001debf01e46a200000713af01b4001d96043bd4001d9602fe568ff0000719f62e84001d401fe2f4001d401eb1567de00007204e3ec4001cea3e9254001cea3d69366bd0000726ac0454001c94661424001c9465262659c000072d1b2844001c3e96c7d4001c3e95e50647b00007339c0a74001be8d6c174001be8d5c55635a000073a3b5c74001b931fe434001b931f14d62390000740ed7bc4001b3d85b574001b3d84d2c61180000747da99a4001ae7eec784001ae7edbd55ff7000074ece8614001a926b7b04001a926a5435ed60000755ec68f4001a3cf233d4001a3cf11a85db5000075d2007540019e77f9cc40019e77e75a5c940000764626cf40019921aa8f4001992196545b73000076bc31a2400193cbca8c400193cbb3955a520000773334a940018e76ca4340018e76b0c75931000077ac3488400189231e76400189230749581000007828505b400183cfe8bd400183cfd01856ef000078a57eab40017e7ced1e40017e7cd30155ce0000792338024001792a65364001792a4c2554ad000079a20b0f400173d8ccfc400173d8b30e538c00007a23209640016e87e7e640016e87d068526b00007aa5f5af400169377f334001693765b8514a00007b29fbf5400163e7d035400163e7b725502900007bafd69140015e985f2b40015e9847934f0800007c3650304001594a2aec4001594a14ca4de700007cbffb84400153fc373f400153fc22934cc600007d4a4f1340014eaf893a40014eaf73d44ba500007dd8047040014963e64d40014963cfc14a8400007e688d8a40014418c91c40014418b4bd496300007efa8b7340013ecec18840013eceaa08484200007f8f89fa4001398589454001398572dd472100008026de084001343cdf914001343cca194600000080bfcaf540012ef50d6b40012ef4f85e44df0000815b2d9f400129ae16a0400129ae02a743be000081f91a9f400124684a134001246834eb429d0000829a8c8b40011f235e5f40011f2349f1417c0000833ebcf5400119df0d2e400119def960405b000083e4cf1e4001149b09394001149af6273f3a0000848bd65140010f58913b40010f587ec83e1900008537d25540010a17097e40010a16fa0b3cf8000085e6ec71400104d7cb20400104d7ba6b3bd70000869dc2414000ff9938014000ff9926c83ab600008756ee394000fa5afa744000fa5ae8823995000088114b0a4000f51d6cd54000f51d58833874000088ce15784000efe252b44000efe24022375300008993e5344000eaa90ff64000eaa8faec363200008a60b2544000e5702a8a4000e570177a351100008b2ef49d4000e03809144000e037f44533f000008c0031634000db010c7d4000db00faa232cf00008cd610184000d5ca74ba4000d5ca651031ae00008dad85df4000d0950e034000d094ff7a308d00008e89e6014000cb60de854000cb60cf572f6c00008f6b6b3e4000c62dee7e4000c62dde872e4b00009052548e4000c0fd23ab4000c0fd13042d2a00009142d2b54000bbccc8aa4000bbccb6462c0900009235540e4000b69dc29d4000b69db2452ae80000932e14104000b16fa7144000b16f987429c70000942b2c634000ac4203f14000ac41f41728a60000952a7f914000a7154f494000a7153de727850000962e672f4000a1eb85ac4000a1eb746426640000974116d040009cc4d01440009cc4c0a025430000986456d34000979ea4a04000979e93c024220000998a8bca400092798ecd400092797c1a230100009ab6d9ba40008d55053e40008d54f20921e000009be64cac400088335026400088333ec620bf00009d26837d4000831230b340008312203d1f9e00009e6a4e3a40007df2def640007df2cdca1e7d00009fb953ca400078d569bf400078d555c11d5c0000a11462bf400073b93b30400073b926491c3b0000a277f60040006e9f04f340006e9ef19a1b1a0000a3e9200040006986dcb040006986cbe119f90000a568f5354000646f68c84000646f59e318d80000a6edf15b40005f5b9f1540005f5b91b917b70000a88ee98b40005a4899a940005a488ade16960000aa35f80a40005537effa40005537e1ae15750000abf066f540005028e84240005028da7714540000adb8c53640004b20086740004b1ffab513330000afb9ae02400046190f3140004619031512120000b1cd6954400041130ffb40004113042c10f10000b3eb150340003c0f130440003c0f08630fd00000b61dc9d94000370c1f0d4000370c15170eaf0000b85ba3384000320b4c014000320b41270d8e0000bab1268a40002d0f029e40002d0ef80a0c6d0000bd3c5f5f400028166873400028165c330b4c0000bff6abbc400023206611400023205c450a2b0000c2d4537540001e2e8f6a40001e2e847d090a0000c5ee48174000193e2fba4000193e25a207e90000c91e9a2640001450dc9b40001450d56306c80000cc7fa88240000f687e3440000f68751005a70000d035cd4340000a81df0c40000a81d75b04860000d40c2755400005a0e7b6400005a0e23c03650000d851b712400000c64586400000c6414002440000dd22e1543ffffbf0544f3ffffbf0517701220000e266c21f4000000000013fffffffffff0122000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def uniformParameters49_correctCertificate : PLift (uniformParameters49.Agrees uniformTable49.slope uniformTable49.budget uniformTable49.offset) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem uniformParameters49_correct : uniformParameters49.Agrees uniformTable49.slope uniformTable49.budget uniformTable49.offset := uniformParameters49_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec49 : RegionSpec 262144 where
  layout := bandLayout262144
  width := 104
  phi := 42
  error := 289
  parameters := uniformParameters49
  slope := uniformTable49.slope
  budget := uniformTable49.budget
  offset := uniformTable49.offset
  agrees := uniformParameters49_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry49P0S0 : regionSpec49.fullGeometry 0 0 :=
  RegionSpec.atZero columns262144P0S0T0N65528

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry49P0S2 : regionSpec49.fullGeometry 0 2 :=
  geo262144_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry49P1S0 : regionSpec49.fullGeometry 1 0 :=
  geo262144_1_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry49P1S2 : regionSpec49.fullGeometry 1 2 :=
  geo262144_1_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry49P2S0 : regionSpec49.fullGeometry 2 0 :=
  geo262144_2_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry49P2S2 : regionSpec49.fullGeometry 2 2 :=
  geo262144_2_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry49P3S0 : regionSpec49.fullGeometry 3 0 :=
  geo262144_3_0

end Goldbach.SmallCompositeAP
end

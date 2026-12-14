import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources124
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources36
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources55

section
namespace Goldbach.SmallCompositeAP

abbrev density25 : ℚ := 44144787456000/(304250263527210*20)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

def evaluateWord : ℕ → ℕ
  | 0 => 0x80000c00006000030000180000c00006000030000180000c00006000030000180000c00006000030000180000c000060000300001
  | 1 => 0x80000bffffdfffff0000180000bffffdfffff0000180000bffffdfffff0000180000bffffdfffff0000180000bffffdfffff00001
  | 2 => 0x7ffffc00005fffff000017ffffc00005fffff000017ffffc00005fffff000017ffffc00005fffff000017ffffc00005fffff00001
  | 3 => 0x7ffffc0000200001000017ffffc0000200001000017ffffc0000200001000017ffffc0000200001000017ffffc000020000100001
  | 4 => 0x7ffffbffffe00003000017ffffbffffe00003000017ffffbffffe00003000017ffffbffffe00003000017ffffbffffe0000300001
  | 5 => 0x80000bffff600013000097fff2c00005fffcb000147fffec0005200028ffffd8000a3fff9600002fffe580004c00025ffffb00001
  | 6 => 0x80000bffffa00009000047fffc400005ffff1000057ffff4000160000affffe80002bfffe200002ffff880002400011ffffd00001
  | 7 => 0x80000bffffe00003000017ffffc00005fffff000007ffffc0000200000fffff800003ffffe00002fffff80000c00005fffff00001
  | 8 => 0x80000c0000200001000008000040000600000fffff800003ffffdfffff000007ffffc000020000300000800004000020000100001
  | 9 => 0x80000c00006000030000180000c0000600002ffffc80000bffff1ffff9000017fffe400006000030000180000c000060000300001
  | 10 => 0x80000c0000a00009000048000440000600010ffff1800013fffc5fffe3000027fff8c000220000300008800024000120000500001
  | 11 => 0x80000c0000e00013000098000dc0000600036fffd880001bfff61fffb1000037ffec40006e000030001b80004c000260000700001
  | 12 => 0x80000bffff5fffef000098000dbffffdfffcafffd880001c000a200051000037ffec3fff95fffff0001b80004bfffddffffb00001
  | 13 => 0x80000bffff9ffff900004800043ffffdffff0ffff18000140003e0001f000027fff8bfffe1fffff00008800023ffff1ffffd00001
  | 14 => 0x80000bffffdfffff0000180000bffffdffffeffffc80000c0001200009000017fffe3ffffdfffff0000180000bffffdfffff00001
  | 15 => 0x80000c000020000100000800003ffffe00000fffff8000040000600003000007ffffc00001fffff00000800004000020000100001
  | 16 => 0x80000c00005fffff000017ffffbffffe00003000007ffffc0000200000fffff80000400005ffffefffff80000bffffe0000300001
  | 17 => 0x80000c00009ffff9000047fffc3ffffe00011000057ffff3fffedffff6ffffe80002c00021ffffeffff8800023ffff20000500001
  | 18 => 0x80000c0000dfffef000097fff2bffffe00037000147fffebfffb1fffd8ffffd8000a40006dffffefffe580004bfffde0000700001
  | 19 => 0x7ffffc0001f921eefffcf71ed041069e002af009618e5c8f1428075ec0e346f7fb4fbffaa5f7cb31c260800188dbc25ffff300001
  | 20 => 0x7ffffc0001a88b00fffdc7a756c07982001b10051085b20509fc97b01cf49c07fd783ffca1fc3410b153800122eea01ffff500001
  | 21 => 0x7ffffc000162625afffe77e2a84030d6000fb0027181e84c495c1db520fc2f77fec7bffe0dfe79703ab08000cbb3b4dffff700001
  | 22 => 0x7ffffc0001208000ffff07f878c0100200081001008080040f0f1f8788ff0007ff803fff01ff80100f0f800083f0001ffff900001
  | 23 => 0x7ffffc0000e01116ffff77feb84003ce00037000518016cc01ec1ff0a0ffd277ffd7bfff95ffe1b0029080004bfddd5ffffb00001
  | 24 => 0x7ffffc0000a00100ffffc7ffe6c00082000110001080020400199fff34fffc07fff83fffe1fffc100033800023ffe01ffffd00001
  | 25 => 0x7ffffc0000600002fffff80000400006000030000180000c0000200000fffff7ffffbffffdfffff0000080000bffffdfffff00001
  | 26 => 0x7ffffc00002000010000080000c0000200001000008000040000200001000008000040000200000fffff800004000020000100001
  | 27 => 0x7ffffbffffdffffefffff800003ffffdfffff0000180000c0000200000fffff7ffffc00006000030000080000c000060000300001
  | 28 => 0x7ffffbffff9fff00ffffc7ffe6bfff81ffff100010800203ffe6a000ccfffc07fff84000220004100033800024002020000500001
  | 29 => 0x7ffffbffff5feeeaffff77feb83ffc35fffcb000518016cbfe14200f60ffd277ffd7c0006e001e70029080004c0222e0000700001
  | 30 => 0x7ffffbffff1f8000ffff07f878bff001fff8100100808003f0f1207878ff0007ff804001020080100f0f800084100020000900001
  | 31 => 0x7ffffbfffedd9da6fffe77e2a83fcf2dfff070027181e84bb6a4224ae0fc2f77fec7c001f60186b03ab08000cc4c4b60000b00001
  | 32 => 0x7ffffbfffe977500fffdc7a756bf8681ffe510051085b202f603a84fe4f49c07fd7840036203cc10b153800125116020000d00001
  | 33 => 0x7ffffbfffe46de12fffcf71ed03ef965ffd53009618e5c88ebd838a140e346f7fb4fc0055e0834f1c26080018f243de0000f00001
  | _ => 0

def evaluate (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 21 j (evaluateWord i) : ℤ) - 1048576

def recoverWord : ℕ → ℕ
  | 0 => 0x800013c7b5fffa25f74800d8c1d3dfeb3f49488184ccd815e7a869ecc96d94072fe73c54f8f096d94072fde7a869ecc8184ccd815feb3f4948800d8c1d3dfffa25f74800013c7b5ff52cad4080ad352c01fc9df6240a898765001e2e8119c07f52cad40200ad352c0802b4d4b01fd4b2b50078ba046702a261d94007f277d890202b4d4b007fd4b2b501df8607c00a079f84001df8607c00881e7e10022079f8400
  | 1 => 0x800051c795ffeae0020802a0058b5fc9b26ac08351f38c65d20ffdc20b02c69da460000000004fd39625be2df0023e07cae0c739e0364d95407fd5ffa74e00151ffe07fffae386e027b184c07a3fbc0a027667591408120adf401a34e8b740866d792201fd116eec080bba44501e64a1b780972c5d2301fb7d48300626629bb0217010fd807f6139ed022079f84008000000001df8607c0077e181f0022079f8400
  | 2 => 0x800078be25ffe138530803be31e05fb5895dc0843230cbf5d1a872cf0965a8b231600000000069a574dcee2e578d3107bcdcf340e04a76a2407fc41ce1fe001ec7ad07fff8741ddff190e700830b6f460186369d100b7414bb401a6b095500830b6f4601ff190e7008039bc6401f3d242e809653daac0122fad13009e7258bc01f3d242e808039bc6401df8607c0080000000022079f840077e181f0022079f8400
  | 3 => 0x80000baecdfffc7aab08008667825ff26c9ab0811b512ecde907fee10b02c69da44e61c00920b02c69da45e907fee10811b512ecdff26c9ab08008667825fffc7aab080000baece00e6f19007cf490ba0279c962f0048beb44c02594f6ab007cf490ba0200e6f19008039bc6401f3d242e809653daac0122fad13009e7258bc01f3d242e808039bc64022079f84005f8607c0022079f8400881e7e10022079f8400
  | 4 => 0x8000113fbdfffadeb88800bfa3935fed62577081661043fde8d439678965a8b2315315c5d520965a8b2315e8d43967881661043fdfed625770800bfa3935fffadeb888000113fbe036209dc0793bec48022bfa802c08000000001b38b8794086c413b801fc9df62407f277d89021b104ee006ce2e1e5020000000008afea00b01e4efb120080d8827701df8607c00a079f84001df8607c00881e7e10022079f8400
  | 5 => 0x7ffff2d9020003b5e6c7ff7a1698200d0646507ef317be8215a51d81c6f89ebb6020000000009076144a01ea5ae27e4810ce84181ff2f9b9b080085e9681fffc4a19480000d270200ad352c07f52cad402036209dc0576789b0021d17ee64080ad352c01ff52cad40802b4d4b01fd4b2b50078ba046702a261d94007f277d890202b4d4b007fd4b2b5022079f84008000000001df8607c0077e181f0022079f8400
  | 6 => 0x7fff416c86003079ca47fa2021206074322e30798473f6b646bbd49b4728289fa360000000008d7d7605cdb9442b64c867b8c094df8bcdd1d0805dfdedfdffcf8635c8000be937dfc9df624086c413b801d4057fd4080000000024c74786c0793bec4802036209dc07f277d89021b104ee006ce2e1e5020000000008afea00b01e4efb120080d8827701df8607c0080000000022079f840077e181f0022079f8400
  | 7 => 0x80001b39a5fff7ebb3a8012cc62cdfe2f3747482292eadc5dca215b268d7d7605ce0d951ca588d7d7605cddca215b2682292eadc5fe2f374748012cc62cdfff7ebb3a80001b39a5fedf520c0836209dc01d4057fd408fc9835801b38b87940836209dc01fedf520c07fb7d483020d88277006ce2e1e5023f260d60075015ff5020d88277007fb7d483022079f84005f8607c0022079f8400881e7e10022079f8400
  | 8 => 0x800001e101ffff61aee8001ac8481ffcbe6e6c8059a2c081f52d713f29076144a014e8f705689076144a01f52d713f28059a2c081ffcbe6e6c8001ac8481ffff61aee800001e101fd84e7b4085c043f6018998a6ec07edf520c025cb1748c0799286de0202ee9114080bba44501e64a1b780972c5d2301fb7d48300626629bb0217010fd807f6139ed01df8607c00a079f84001df8607c00881e7e10022079f8400
  | 9 => 0x7fff758a1600231c3487fbc436dd605302dae07b719977c630af2c2686926bf8d0600000000096d94072fdcf50d3d98848e66883dfacfd25208043bc922dffdce3cb880008a75ee0120adf407c9df624022bfa802c070367ca8024c74786c07c9df624020120adf407fb7d483020d88277006ce2e1e5023f260d60075015ff5020d88277007fb7d483022079f84008000000001df8607c0077e181f0022079f8400
  | 10 => 0x80008a75edffdce3cb88043bc922dfacfd2520848e66883dcf50d3d9896d94072fe0000000006926bf8d0630af2c2687b719977c605302dae07fbc436dd600231c3487fff758a160120adf407c9df624022bfa802c070367ca8024c74786c07c9df624020120adf407fb7d483020d88277006ce2e1e5023f260d60075015ff5020d88277007fb7d48301df8607c0080000000022079f840077e181f0022079f8400
  | 11 => 0x7ffffe1f0200009e5127ffe537b820034191947fa65d3f820ad28ec0e6f89ebb602b1708fa986f89ebb6020ad28ec0e7fa65d3f820034191947ffe537b8200009e5127ffffe1f01fd84e7b4085c043f6018998a6ec07edf520c025cb1748c0799286de0202ee9114080bba44501e64a1b780972c5d2301fb7d48300626629bb0217010fd807f6139ed022079f84005f8607c0022079f8400881e7e10022079f8400
  | 12 => 0x7fffe4c65e0008144c67fed339d3601d0c8b8c7dd6d1523e235dea4da728289fa35f26ae35a8728289fa36235dea4da7dd6d1523e01d0c8b8c7fed339d360008144c67fffe4c65dfedf520c0836209dc01d4057fd408fc9835801b38b87940836209dc01fedf520c07fb7d483020d88277006ce2e1e5023f260d60075015ff5020d88277007fb7d48301df8607c00a079f84001df8607c00881e7e10022079f8400
  | 13 => 0x8000be937dffcf8635c805dfdedfdf8bcdd1d0867b8c094db9442b64c8d7d7605ce000000000728289fa3646bbd49b4798473f6b6074322e307fa2021206003079ca47fff416c85fc9df624086c413b801d4057fd4080000000024c74786c0793bec4802036209dc07f277d89021b104ee006ce2e1e5020000000008afea00b01e4efb120080d88277022079f84008000000001df8607c0077e181f0022079f8400
  | 14 => 0x80000d2701fffc4a19480085e9681ff2f9b9b0810ce84181ea5ae27e49076144a020000000006f89ebb60215a51d81c7ef317be8200d0646507ff7a169820003b5e6c7ffff2d90200ad352c07f52cad402036209dc0576789b0021d17ee64080ad352c01ff52cad40802b4d4b01fd4b2b50078ba046702a261d94007f277d890202b4d4b007fd4b2b501df8607c0080000000022079f840077e181f0022079f8400
  | 15 => 0x7fffeec0460005214787ff405c6ce0129da8907e99efbc06172bc698869a574dceecea3a2ae069a574dcee172bc69887e99efbc060129da8907ff405c6ce0005214787fffeec046036209dc0793bec48022bfa802c08000000001b38b8794086c413b801fc9df62407f277d89021b104ee006ce2e1e5020000000008afea00b01e4efb120080d88277022079f84005f8607c0022079f8400881e7e10022079f8400
  | 16 => 0x7ffff451360003855507ff79987de00d9365507ee4aed13616f8011f04fd39625bf19e3ff6e04fd39625be16f8011f07ee4aed13600d9365507ff79987de0003855507ffff4513600e6f19007cf490ba0279c962f0048beb44c02594f6ab007cf490ba0200e6f19008039bc6401f3d242e809653daac0122fad13009e7258bc01f3d242e808039bc6401df8607c00a079f84001df8607c00881e7e10022079f8400
  | 17 => 0x7fff8741de001ec7ad07fc41ce1fe04a76a2407bcdcf340e2e578d31069a574dcee000000000965a8b2315d1a872cf0843230cbf5fb5895dc0803be31e05ffe138530800078be25ff190e700830b6f460186369d100b7414bb401a6b095500830b6f4601ff190e7008039bc6401f3d242e809653daac0122fad13009e7258bc01f3d242e808039bc64022079f84008000000001df8607c0077e181f0022079f8400
  | 18 => 0x7fffae386e00151ffe07fd5ffa74e0364d95407cae0c739e2df0023e04fd39625be000000000b02c69da45d20ffdc208351f38c65fc9b26ac0802a0058b5ffeae0020800051c796027b184c07a3fbc0a027667591408120adf401a34e8b740866d792201fd116eec080bba44501e64a1b780972c5d2301fb7d48300626629bb0217010fd807f6139ed01df8607c0080000000022079f840077e181f0022079f8400
  | 19 => 0x7fffec384e0005da08c7ff273e2c6014c0b6b87e7b3327ee1857961346926bf8d058c3ab07106926bf8d061857961347e7b3327ee014c0b6b87ff273e2c60005da08c7fffec384dff52cad4080ad352c01fc9df6240a898765001e2e8119c07f52cad40200ad352c0802b4d4b01fd4b2b50078ba046702a261d94007f277d890202b4d4b007fd4b2b5022079f84005f8607c0022079f8400881e7e10022079f8400
  | _ => 0

def recover (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 38 j (recoverWord i) : ℤ) - 137438953472

def expression (c i j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 34, recover c t * (evaluate t i * evaluate t j)

def coefficient (c i j : ℕ) : ℤ :=
  if j = residueMap25.difference c i then 174356582400 else 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid25 := referenceWith (r:=25) residueMap25 residueMap25_valid (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def wheel_density25Certificate : PLift (ErrorBound 25 LogShort.wheel (955514880/131710070791) (587484512/1616615)) :=
  ⟨by
  have origin : ShiftLimits 25 1939938 414720 13080222 13494942 550766730 1784743 (prefixStage1939938.count 1) := by
    unfold ShiftLimits
    decide +kernel
  have start := period_density (by decide) (by decide) (by decide) (by decide) prefixStage1939938 profile1939938 origin
  have at23 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) start
  have at29 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) at23
  have at31 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) at29
  have at37 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) at31
  have at41 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) at37
  have result := period_wheel at41 (by decide) (by decide)
  convert result using 2 <;> norm_num⟩

theorem wheel_density25 : ErrorBound 25 LogShort.wheel (955514880/131710070791) (587484512/1616615) := wheel_density25Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace Bucket25

namespace SourceBucketTable25Details
end SourceBucketTable25Details
open SourceBucketTable25Details

private def SourceBucketTable25Details.counts (a : ℕ) := lane 32 a 0x6eb29a006eb2a2006eb29d006eb29100000000006eb291006eb296006eb2a0006eb29100000000006eb2a8006eb295006eb2a0006eb29400000000006eb29b006eb2a0006eb290006eb2a300000000006eb29c006eb29a006eb299006eb2a400000000

def coefficient (i : ℕ) : ℚ := (lane 48 i 0xc73a0c190000c7b4207c0000c82ef2160000c8aac3930000c92757b80000c9a4b0f00000ca228ee40000caa246320000cb22cca80000cba424e80000cc260a830000cca90e7b0000cd2d7f680000cdb31a120000ce394b940000cec283ae0000cf4c5aea0000cfd682420000d0614ae90000d0ee53ed0000d17c05110000d20a0adc0000d298bb260000d329ccf70000d3bc9ec40000d44fcb760000d4e3af470000d577ef520000d60e03550000d6a476530000d73d2d370000d7d7d4dd0000d87549920000d9138ff10000d9b380430000da5448ef0000daf65a740000db9a2ab20000dc3eddee0000dce4ea4a0000dd8c557a0000de359d8a0000dee148d40000df8ee9a80000e03f0dbd0000e0f141fc0000e1a50a8c0000e259e4a80000e31207470000e3cab8f60000e4851d150000e5413bb40000e5fe85ea0000e6bc67510000e77d4b140000e841ec1f0000e90730540000e9cdbe100000ea96423c0000eb60c6e00000ec2bf89f0000ecf938ae0000edc891d20000ee9b82e90000ef70ab6f0000f04693c40000f11ec3b00000f1f947c70000f2d7ca890000f3b8c50a0000f4a17dc50000f58b1b330000f67a3a940000f76c34290000f8601e4d0000f95801d50000fa51ee960000fb5007ea0000fc54a8bf0000fd5b8a000000fe638f380000ff6de4060001007cf7a20001018fb723000102a4f783000103be0f64000104d87532000105f990300001071c0c7500010845a2ec00010975293d00010aa7be7300010be0a1c000010d1e6bdf00010e5f909c00010fa5dfcf000110f184b4000112448d8a0001139d599c000114fa195900011658dbaa000117c2068100011931bd5500011ab1b18900011c368ddf00011dbdea6300011f4a604a000120e9c7bb00012297dce40001244901b10001260067b7000127c1883400012985ff8900012b54c96800012d2e613500012f134b2b0001310c54150001330996ea00013513f6ef0001372776d00001393fa57e00013b61724900013da2498300014005e9880001426fbf29000144e662d400014763a10300014a04142100014cac0aae00014f6b965c0001524468f90001552f1e34000158365cce00015b5c695600015e8d47a6000161f8ea710001657155b00001691271d000016cd0d15800017105ed6b000175629065000179d4128800017e71c17c00018326d6c20001880d9dbb00018d652eae0001931f9bd80001992448dd00019fa797630001a659dd4f0001ad727b770001b53dc8a80001bd4cb9000001c64533a70001d062d9310001db716476000000000000:ℚ)/2^40

def offsetLow (i : ℕ) : ℚ := (lane 48 i 0x4006b079ac104006a4f6044940069973064640068df0ef414006826f83af400676eec71e40066b6e7f3640065fefd57240065471dfbc400648f49cda40063d77d2ac400631fbfb2d4006268156b440061b07aadc40060f8e7b2e40060417c1e04005f8a18b204005ed2b93ab4005e1b61d104005d6426f3e4005cacf448b4005bf5c5bca4005b3e9f6a64005a87966ce40059d0a2ac14005919b33b14005862cc71940057abe9dd940056f51d111400563e549d54005587a6af340054d10ef6c400541a9730340053642885740052adcc6e040051f779a3a400514134f83400508b032cc4004fd4daf7c4004f1ec14354004e68b60854004db2be6824004cfcdfaaf4004c4714f5e4004b9163ced4004adbc71ef4004a263a1854004970b7af540048bb550a64004805f7d484004750aac78400469b6e26b40045e63c70c400453110520400447bfffd640043c7119b5400431229045400425d4bf8540041a8805f740040f3c6455400403f122534003f8a6fcf94003ed5df6dc4003e216d7c94003d6d0e1924003cb8b4e424003c046e8344003b503b2bc4003a9c27ea840039e8282e64003934645a04003880a736440037cd137b6400371994a47400366623eff40035b2cfe9040034ff8a56a400344c6226e400339966e1440032e67ae5740032339692d4003180c1a7240030ce0bf87400301b6e1e34002f68e06954002eb66b14b4002e03fde824002d51ba3844002c9f7efe24002bed6eac84002b3b815784002a89a5b6c40029d7ee2d34002926521ea4002874c8aad40027c35b89840027120b1634002660e1a7040025afd606540024fedea3c400244df1629400239d37e8e40022ec9e5cd400223c514d0400218c1abc940020dbef93f400202bdb5094001f7c19a764001ecc959854001e1d1e0ab4001d6dbfd4a4001cbe886624001c0f5e14b4001b605bcfd4001ab18258d4001a02d2d1940019546b3c140018a61275440017f7e697d4001749d97a4400169bdbd7540015edfdced400154081a6040014936d44240013e66accd40013398c990400128cc0d9d40011e0545b64001133fb93f4001087df1cb4000fdc0126f4000f304e3eb4000e84ddbb94000dd9b23ca4000d2e9e5124000c84057544000bd9863954000b2f566714000a855d66340009dc334774000933490f4400088a7f9de40007e1f9abe4000739966a340006917abdc40005e9f79204000542efed7400049c3fc9840003f61b83b40003502889140002aa9c4914000205b626040001610b10240000bd1decb400001a059623ffff778ad19400000000000:ℚ)-2^46

def offsetHigh (i : ℕ) : ℚ := (lane 48 i 0x4006b079bb614006a4f611a940069973141440068df0fbdf4006826f9259400676eed5c840066b6e8fd140065fefe72040065471ef7a400648f4ad0640063d77e3d4400631fc0c5540062681682e40061b07bb5140060f8e8afe40060417d4444005f8a19bb04005ed2ba3874005e1b62dff4005d6427e084005cacf525c4005bf5c68894005b3ea05544005a87976a940059d0a3a9c4005919b449e4005862cd6f440057abeadb440056f51dfbe400563e5578b4005587a76bc40054d10fd58400541a97fdd40053642958340052adcd43540051f77a6ea400514135baa400508b0408d4004fd4dbd4b4004f1ec216e4004e68b6fa94004db2bf6814004cfce09664004c4715fc94004b9164c634004adbc82ac4004a263b42c4004970b8c8b40048bb5623c4004805f8d974004750abdf3400469b6f1fc40045e63d6b84004531113da400447c00e2040043c7128d840043122a03b400425d4cd7e40041a8811ec40040f3c71fb400403f12fde4003f8a70a9f4003ed5e06344003e216e9074003d6d0f27e4003cb8b60074003c046f87e4003b503c1034003a9c28b5b40039e828fd64003934653574003880a835040037cd1467a400371995940400366624d7140035b2d0e1040034ff8b58b400344c6324f400339967d8940032e67bcda4003233977c64003180c286b40030ce0cf1b400301b6f29e4002f68e15b44002eb66bee24002e03feaa14002d51bb1884002c9f7fef24002bed6f8cc4002b3b8221b4002a89a67dd40029d7eee99400292652db84002874c962a40027c35c3e440027120bbce4002660e24b440025afd6b1b40024fedf4cf400244df2087400239d38a4440022ec9f024400223c52015400218c1b58140020dbf02ae400202bdbd6f4001f7c1a3ea4001ecc962184001e1d1e8364001d6dc05a74001cbe8904a4001c0f5ec3a4001b605c6ca4001ab182f5f4001a02d35b040019546bcbc40018a612f7240017f7e73e54001749da09d400169bdc7b640015edfe5f640015408249140014936dedc40013e66b5ac40013398d204400128cc171540011e054e2a4001133fc0154001087df96f4000fdc01a6d4000f304eb0f4000e84de2334000dd9b29314000d2e9eb7d4000c8405cba4000bd986a954000b2f56b354000a855dcda40009dc33b19400093349672400088a8000f40007e1fa126400073996cba40006917b0aa40005e9f7d784000542f0409400049c4020840003f61be32400035028ec940002aa9c9214000205b663440001610b4fc40000bd1e270400001a05c933ffff778af0c400000000000:ℚ)-2^46


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.counts_at_baseCertificate : PLift (∀ a : Fin 25, a.val.Coprime 25 → counts a.val=wheelStage25.count a.val (10^9)) :=
  ⟨by decide +kernel⟩

private theorem SourceBucketTable25Details.counts_at_base : ∀ a : Fin 25, a.val.Coprime 25 → counts a.val=wheelStage25.count a.val (10^9) := SourceBucketTable25Details.counts_at_baseCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.slopesCertificate : PLift (∀ i : Fin 157, coefficient i.val ≤ density25*fixedSlope (divisorRep i.val) ∧
    density25*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ)) :=
  ⟨checkSlope density25 coefficient (by decide +kernel)⟩

private theorem SourceBucketTable25Details.slopes : ∀ i : Fin 157, coefficient i.val ≤ density25*fixedSlope (divisorRep i.val) ∧
    density25*fixedSlope (divisorRep i.val) ≤ coefficient i.val+1/(2^40:ℚ) := SourceBucketTable25Details.slopesCertificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds1Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 1 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 1 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 1 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds1 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 1 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 1 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds1Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds2Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 2 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 2 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 2 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds2 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 2 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 2 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds2Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds3Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 3 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 3 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 3 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds3 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 3 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 3 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds3Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds4Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 4 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 4 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 4 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds4 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 4 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 4 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds4Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds6Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 6 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 6 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 6 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds6 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 6 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 6 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds6Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds7Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 7 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 7 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 7 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds7 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 7 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 7 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds7Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds8Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 8 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 8 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 8 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds8 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 8 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 8 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds8Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds9Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 9 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 9 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 9 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds9 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 9 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 9 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds9Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds11Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 11 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 11 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 11 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds11 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 11 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 11 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds11Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds12Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 12 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 12 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 12 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds12 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 12 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 12 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds12Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds13Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 13 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 13 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 13 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds13 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 13 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 13 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds13Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds14Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 14 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 14 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 14 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds14 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 14 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 14 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds14Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds16Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 16 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 16 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 16 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds16 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 16 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 16 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds16Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds17Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 17 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 17 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 17 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds17 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 17 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 17 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds17Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds18Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 18 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 18 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 18 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds18 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 18 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 18 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds18Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds19Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 19 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 19 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 19 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds19 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 19 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 19 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds19Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds21Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 21 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 21 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 21 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds21 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 21 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 21 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds21Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds22Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 22 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 22 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 22 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds22 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 22 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 22 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds22Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds23Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 23 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 23 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 23 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds23 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 23 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 23 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds23Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceBucketTable25Details.bounds24Certificate : PLift (∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 24 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 24 (divisorRep i.val) counts density25 ≤ offsetHigh i.val) :=
  ⟨checkOffset 25 24 counts density25 offsetLow offsetHigh (by decide +kernel)⟩

private theorem SourceBucketTable25Details.bounds24 : ∀ i : Fin 157, offsetLow i.val ≤ storedOffset false 25 24 (divisorRep i.val) counts density25 ∧
    storedOffset true 25 24 (divisorRep i.val) counts density25 ≤ offsetHigh i.val := SourceBucketTable25Details.bounds24Certificate.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup {a b : ℕ} (ha : a < 25) (hc : a.Coprime 25) (hb : b ≤ 1000) :
    let i := divisorIndex b
    coefficient i ≤ density25*fixedSlope b ∧ density25*fixedSlope b ≤ coefficient i+1/(2^40:ℚ) ∧
    offsetLow i ≤ fixedOffset false 25 a b wheelStage25.count density25 ∧
    fixedOffset true 25 a b wheelStage25.count density25 ≤ offsetHigh i := by
  have it := (divisor_rep ⟨b,by omega⟩).2.2
  change divisorIndex b ≤ 156 at it
  let i : Fin 157 := ⟨divisorIndex b,by omega⟩
  have sl := slopes i
  have bounds : ∀ r : Fin 25, r.val.Coprime 25 → offsetLow i.val ≤ storedOffset false 25 r.val (divisorRep i.val) counts density25 ∧
      storedOffset true 25 r.val (divisorRep i.val) counts density25 ≤ offsetHigh i.val := by
    intro r h
    fin_cases r
    · exact False.elim ((by decide : ¬ Nat.Coprime 0 25) h)
    · exact bounds1 i
    · exact bounds2 i
    · exact bounds3 i
    · exact bounds4 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 5 25) h)
    · exact bounds6 i
    · exact bounds7 i
    · exact bounds8 i
    · exact bounds9 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 10 25) h)
    · exact bounds11 i
    · exact bounds12 i
    · exact bounds13 i
    · exact bounds14 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 15 25) h)
    · exact bounds16 i
    · exact bounds17 i
    · exact bounds18 i
    · exact bounds19 i
    · exact False.elim ((by decide : ¬ Nat.Coprime 20 25) h)
    · exact bounds21 i
    · exact bounds22 i
    · exact bounds23 i
    · exact bounds24 i
  have z := bounds ⟨a,ha⟩ hc
  have eqn (u : Bool) : storedOffset u 25 a (divisorRep i.val) counts density25=fixedOffset u 25 a b wheelStage25.count density25 := by
    rw [← storedOffset_rep u 25 a b counts density25 hb]
    exact storedOffset_eq u density25 (by decide) ha hc hb (fun r h1 h2 => counts_at_base ⟨r,h1⟩ h2)
  dsimp only [i] at sl z eqn
  rw [fixedSlope_rep hb] at sl
  rw [eqn false,eqn true] at z
  exact ⟨sl.1,sl.2,z.1,z.2⟩

end Bucket25

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def discrepancyPrimes25 : List ℕ := [2,3,7,11,13,17,19,23,29,31,37,41]
def discrepancyOffset25 := progressionOffset 60850052705442 53548046380789

noncomputable def discrepancyCheck25 (a p : ℕ) :=
  bandPageOk 25 a (discrepancyOffset25 a) 12 23887872000 131710070791 46 p discrepancyPrimes25 wheelStage25.count

def DiscrepancyRange25 (first n : ℕ) : Prop :=
  ∀ a : Fin 25, a.val.Coprime 25 → ∀ i : Fin n, discrepancyCheck25 a.val (first+i.val)=true

theorem discrepancyRange25_join {first l r : ℕ}
    (left : DiscrepancyRange25 first l) (right : DiscrepancyRange25 (first+l) r) :
    DiscrepancyRange25 first (l+r) := by
  intro a ha i
  by_cases h : i.val < l
  · exact left a ha ⟨i.val,h⟩
  · have u := i.isLt
    simpa only [show first+l+(i.val-l)=first+i.val by omega] using right a ha ⟨i.val-l,by omega⟩

theorem discrepancy_prefix25 {limit pages : ℕ} (cover : limit ≤ (25*64)*(pages*2^12))
    (checks : DiscrepancyRange25 0 pages) : RankBand 25 limit wheelStage25.count density25 58 := by
  have shift : ∀ a : Fin 25, 25*(discrepancyOffset25 a.val+1) ≡ a.val [MOD discrepancyPrimes25.prod] := by
    decide +kernel
  exact rankBand_of_pages (ps:=discrepancyPrimes25) (off:=discrepancyOffset25) (k:=12) (pages:=pages)
    (num:=23887872000) (den:=131710070791) (err:=46) wheelStage25.correct (by decide) (by decide)
    (fun a ha => shift ⟨a,ha⟩) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover
    (fun a ha hc p hp => by simpa only [Nat.zero_add,discrepancyCheck25] using checks ⟨a,ha⟩ hc ⟨p,hp⟩)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis0Certificate : PLift (∀ i j : Fin 20, expression 0 i.val j.val = coefficient 0 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis0 : ∀ i j : Fin 20, expression 0 i.val j.val = coefficient 0 i.val j.val := basis0Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis1Certificate : PLift (∀ i j : Fin 20, expression 1 i.val j.val = coefficient 1 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis1 : ∀ i j : Fin 20, expression 1 i.val j.val = coefficient 1 i.val j.val := basis1Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis10Certificate : PLift (∀ i j : Fin 20, expression 10 i.val j.val = coefficient 10 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis10 : ∀ i j : Fin 20, expression 10 i.val j.val = coefficient 10 i.val j.val := basis10Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis11Certificate : PLift (∀ i j : Fin 20, expression 11 i.val j.val = coefficient 11 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis11 : ∀ i j : Fin 20, expression 11 i.val j.val = coefficient 11 i.val j.val := basis11Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis12Certificate : PLift (∀ i j : Fin 20, expression 12 i.val j.val = coefficient 12 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis12 : ∀ i j : Fin 20, expression 12 i.val j.val = coefficient 12 i.val j.val := basis12Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis13Certificate : PLift (∀ i j : Fin 20, expression 13 i.val j.val = coefficient 13 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis13 : ∀ i j : Fin 20, expression 13 i.val j.val = coefficient 13 i.val j.val := basis13Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis14Certificate : PLift (∀ i j : Fin 20, expression 14 i.val j.val = coefficient 14 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis14 : ∀ i j : Fin 20, expression 14 i.val j.val = coefficient 14 i.val j.val := basis14Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis15Certificate : PLift (∀ i j : Fin 20, expression 15 i.val j.val = coefficient 15 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis15 : ∀ i j : Fin 20, expression 15 i.val j.val = coefficient 15 i.val j.val := basis15Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis16Certificate : PLift (∀ i j : Fin 20, expression 16 i.val j.val = coefficient 16 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis16 : ∀ i j : Fin 20, expression 16 i.val j.val = coefficient 16 i.val j.val := basis16Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis17Certificate : PLift (∀ i j : Fin 20, expression 17 i.val j.val = coefficient 17 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis17 : ∀ i j : Fin 20, expression 17 i.val j.val = coefficient 17 i.val j.val := basis17Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis18Certificate : PLift (∀ i j : Fin 20, expression 18 i.val j.val = coefficient 18 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis18 : ∀ i j : Fin 20, expression 18 i.val j.val = coefficient 18 i.val j.val := basis18Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis19Certificate : PLift (∀ i j : Fin 20, expression 19 i.val j.val = coefficient 19 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis19 : ∀ i j : Fin 20, expression 19 i.val j.val = coefficient 19 i.val j.val := basis19Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis2Certificate : PLift (∀ i j : Fin 20, expression 2 i.val j.val = coefficient 2 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis2 : ∀ i j : Fin 20, expression 2 i.val j.val = coefficient 2 i.val j.val := basis2Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis3Certificate : PLift (∀ i j : Fin 20, expression 3 i.val j.val = coefficient 3 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis3 : ∀ i j : Fin 20, expression 3 i.val j.val = coefficient 3 i.val j.val := basis3Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis4Certificate : PLift (∀ i j : Fin 20, expression 4 i.val j.val = coefficient 4 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis4 : ∀ i j : Fin 20, expression 4 i.val j.val = coefficient 4 i.val j.val := basis4Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis5Certificate : PLift (∀ i j : Fin 20, expression 5 i.val j.val = coefficient 5 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis5 : ∀ i j : Fin 20, expression 5 i.val j.val = coefficient 5 i.val j.val := basis5Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis6Certificate : PLift (∀ i j : Fin 20, expression 6 i.val j.val = coefficient 6 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis6 : ∀ i j : Fin 20, expression 6 i.val j.val = coefficient 6 i.val j.val := basis6Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis7Certificate : PLift (∀ i j : Fin 20, expression 7 i.val j.val = coefficient 7 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis7 : ∀ i j : Fin 20, expression 7 i.val j.val = coefficient 7 i.val j.val := basis7Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis8Certificate : PLift (∀ i j : Fin 20, expression 8 i.val j.val = coefficient 8 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis8 : ∀ i j : Fin 20, expression 8 i.val j.val = coefficient 8 i.val j.val := basis8Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis9Certificate : PLift (∀ i j : Fin 20, expression 9 i.val j.val = coefficient 9 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis9 : ∀ i j : Fin 20, expression 9 i.val j.val = coefficient 9 i.val j.val := basis9Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP

def source25 {d t : ℕ} (b : HistBank.Block 25 d t) : AtomSource grid25 d t where
  data := b.data 26
  exactData a ha := b.correct 26 (by decide) (by decide) a ha

noncomputable def publishedRow25 : GridRow grid25 1 :=
  initialFromSource grid25 (source25 publishedRoot25) (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

abbrev error25 : ℚ := 587484512/1616615

theorem sample_density25 : Density.ErrorBound 25 LogShort.wheel (density25:ℝ) (error25:ℝ) := by
  convert wheel_density25 using 2 <;> norm_num [density25,error25]

theorem tier_rank25 (band : RankBand 25 (10^12/97) wheelStage25.count density25 58)
    {a x : ℕ} (ha : a < 25) (hc : a.Coprime 25) (hu : x ≤ 10^12) :
    |(signedRank 25 a x wheelStage25.count:ℚ)-rankModel 25 a x wheelStage25.count density25|≤
      (tailDivs x).card*tierError 58 306 11 (bucketFor (x/10^9)-1) :=
  tier_error_of_range wheelStage25.correct (by decide) (by decide) (by decide) ha hc hu (by decide : 0 < 97)
    sample_density25 (by decide +kernel) (by decide +kernel) (by decide) band

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def plan : GroupProduct residueMap25 where
  points := 34
  denominator := 174356582400
  positive := by decide
  evaluate := evaluate
  recover := recover
  basis c := by
    change Fin 20 at c
    fin_cases c
    · exact basis0
    · exact basis1
    · exact basis2
    · exact basis3
    · exact basis4
    · exact basis5
    · exact basis6
    · exact basis7
    · exact basis8
    · exact basis9
    · exact basis10
    · exact basis11
    · exact basis12
    · exact basis13
    · exact basis14
    · exact basis15
    · exact basis16
    · exact basis17
    · exact basis18
    · exact basis19

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic25
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedRow25D1Details
end SourceSortedRow25D1Details
open SourceSortedRow25D1Details

private noncomputable def SourceSortedRow25D1Details.sourceRow : GridRow grid25 1 := publishedRow25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word0 : {v : ℕ // v=sourceRow.data 0} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word1 : {v : ℕ // v=sourceRow.data 1} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word2 : {v : ℕ // v=sourceRow.data 2} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word3 : {v : ℕ // v=sourceRow.data 3} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word4 : {v : ℕ // v=sourceRow.data 4} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word5 : {v : ℕ // v=sourceRow.data 5} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word6 : {v : ℕ // v=sourceRow.data 6} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word7 : {v : ℕ // v=sourceRow.data 7} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word8 : {v : ℕ // v=sourceRow.data 8} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word9 : {v : ℕ // v=sourceRow.data 9} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word10 : {v : ℕ // v=sourceRow.data 10} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word11 : {v : ℕ // v=sourceRow.data 11} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word12 : {v : ℕ // v=sourceRow.data 12} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word13 : {v : ℕ // v=sourceRow.data 13} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word14 : {v : ℕ // v=sourceRow.data 14} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word15 : {v : ℕ // v=sourceRow.data 15} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word16 : {v : ℕ // v=sourceRow.data 16} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word17 : {v : ℕ // v=sourceRow.data 17} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word18 : {v : ℕ // v=sourceRow.data 18} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceSortedRow25D1Details.word19 : {v : ℕ // v=sourceRow.data 19} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

noncomputable def row25_1 : GridRow grid25 1 := memoGridRow sourceRow fun
  | ⟨0,_⟩ => word0
  | ⟨1,_⟩ => word1
  | ⟨2,_⟩ => word2
  | ⟨3,_⟩ => word3
  | ⟨4,_⟩ => word4
  | ⟨5,_⟩ => word5
  | ⟨6,_⟩ => word6
  | ⟨7,_⟩ => word7
  | ⟨8,_⟩ => word8
  | ⟨9,_⟩ => word9
  | ⟨10,_⟩ => word10
  | ⟨11,_⟩ => word11
  | ⟨12,_⟩ => word12
  | ⟨13,_⟩ => word13
  | ⟨14,_⟩ => word14
  | ⟨15,_⟩ => word15
  | ⟨16,_⟩ => word16
  | ⟨17,_⟩ => word17
  | ⟨18,_⟩ => word18
  | ⟨19,_⟩ => word19
  | ⟨c+20,h⟩ => False.elim (by change c+20 < 20 at h; omega)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

theorem bin_rank25 (band : RankBand 25 (10^12/71) wheelStage25.count density25 58)
    {a x : ℕ} (ha : a < 25) (hc : a.Coprime 25) (hu : x ≤ 10^12) :
    |(signedRank 25 a x wheelStage25.count:ℚ)-rankModel 25 a x wheelStage25.count density25|≤
      (tailDivs x).card*tierError 58 306 6 (bucketFor (x/10^9)-1) :=
  tier_error_of_range wheelStage25.correct (by decide) (by decide) (by decide) ha hc hu (by decide : 0 < 71)
    sample_density25 (by decide +kernel) (by decide +kernel) (by decide) band

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint25D2 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic25.plan (26*gridSpan grid25 2) t row25_1.data row25_1.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Boxes PrimePowerAP.BinTransfer

def slope25 (k : ℕ) : ℕ := ⌊Bucket25.coefficient k*2^40⌋₊
def allowance25 (k : ℕ) : ℕ := 364+58*(k-1)+306*min (k-1) 6+⌈(k-1:ℕ)*density25⌉₊
def offset25 (upper : Bool) (k : ℕ) : ℤ :=
  if upper then ⌈Bucket25.offsetHigh k⌉+1 else ⌊Bucket25.offsetLow k⌋-1

namespace SourceBinBounds25Details
end SourceBinBounds25Details
open SourceBinBounds25Details

set_option maxRecDepth 50000 in
private noncomputable def SourceBinBounds25Details.parameters25Certificate : PLift (∀ k : Fin 157,
    (slope25 k.val:ℚ)/2^40=Bucket25.coefficient k.val ∧
    error25+((k.val-1:ℕ):ℚ)*(density25+tierError 58 306 6 (k.val-1)) ≤ allowance25 k.val) :=
  ⟨by
  decide +kernel⟩

private theorem SourceBinBounds25Details.parameters25 : ∀ k : Fin 157,
    (slope25 k.val:ℚ)/2^40=Bucket25.coefficient k.val ∧
    error25+((k.val-1:ℕ):ℚ)*(density25+tierError 58 306 6 (k.val-1)) ≤ allowance25 k.val := SourceBinBounds25Details.parameters25Certificate.down

set_option maxRecDepth 50000 in
private noncomputable def SourceBinBounds25Details.leading25Certificate : PLift (∀ b : Fin 1001, 0 < b.val →
    2^40*(allowance25 (bucketFor b.val)+1) ≤ slope25 (bucketFor b.val)*(b.val*10^9)) :=
  ⟨by
  decide +kernel⟩

private theorem SourceBinBounds25Details.leading25 : ∀ b : Fin 1001, 0 < b.val →
    2^40*(allowance25 (bucketFor b.val)+1) ≤ slope25 (bucketFor b.val)*(b.val*10^9) := SourceBinBounds25Details.leading25Certificate.down

theorem bin_leading25 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    2^40*(allowance25 (bucketFor (n/10^9))+1) ≤ slope25 (bucketFor (n/10^9))*n := by
  have low : 0 < n/10^9 := Nat.div_pos (by omega) (by decide)
  have high : n/10^9 ≤ 1000 := (Nat.div_le_div_right hu).trans (by decide)
  exact (leading25 ⟨n/10^9,by omega⟩ low).trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

theorem bin_model25 (rank : RankBand 25 (10^12/71) wheelStage25.count density25 58)
    {a n j : ℕ} (ha : a < 25) (hc : a.Coprime 25) (hn : 0 < n) (hu : n ≤ 10^12)
    (hj : logBin 262144 n=j) {b : Box} (hb : b=ShortInt.shortBox 262144 25 (10^9) a j) :
    let k := bucketFor (n/10^9)
    (modelLow 262144 b (affineEnd false 262144 j n ((slope25 k:ℚ)/2^40)
        (allowance25 k+1:ℕ) (offset25 false k)) 364 : ℝ) ≤ FiniteBand.psi 25 a n ∧
    FiniteBand.psi 25 a n ≤ (modelHigh 262144 j b (affineEnd true 262144 j n ((slope25 k:ℚ)/2^40)
        (allowance25 k+1:ℕ) (offset25 true k)) 364 : ℝ) := by
  intro k
  have small : n/10^9 ≤ 1000 := (Nat.div_le_div_right hu).trans (by decide)
  have key : k=divisorIndex (n/10^9) := bucketFor_eq small
  have cap := (divisor_rep ⟨n/10^9,by omega⟩).2.2
  change divisorIndex (n/10^9) ≤ 156 at cap
  obtain ⟨slope,budget⟩ := parameters25 ⟨k,by omega⟩
  obtain ⟨sl,su,fl,fu⟩ := Bucket25.lookup ha hc small
  rw [← key] at sl su fl fu
  have low := (Int.floor_le (Bucket25.offsetLow k)).trans fl
  have high := fu.trans (Int.le_ceil (Bucket25.offsetHigh k))
  obtain ⟨l,u⟩ := rounded_points_of_rank_error wheelStage25.correct (by decide) (by decide) (by decide)
    ha hc (by decide +kernel) sample_density25 (by decide +kernel) (bin_rank25 rank ha hc hu) hn hu hj hb sl su low high budget
  have en : error25 ≤ 364 := by decide +kernel
  have lm {z : ℚ} : modelLow 262144 b z 364 ≤ modelLow 262144 b z error25 := by unfold modelLow; linarith
  have um {z : ℚ} : modelHigh 262144 j b z error25 ≤ modelHigh 262144 j b z 364 := by unfold modelHigh; linarith
  rw [show (slope25 k:ℚ)/2^40=Bucket25.coefficient k from slope]
  simp only [offset25,Bool.false_eq_true,ite_false,ite_true,Int.cast_sub,Int.cast_one,Int.cast_add,Nat.cast_add,Nat.cast_one]
  exact ⟨(Rat.cast_le.mpr lm).trans l,u.trans (Rat.cast_le.mpr um)⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T0 := savedNatural (cyclotomicPoint25D2 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T1 := savedNatural (cyclotomicPoint25D2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T2 := savedNatural (cyclotomicPoint25D2 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T12 := savedNatural (cyclotomicPoint25D2 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T13 := savedNatural (cyclotomicPoint25D2 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T14 := savedNatural (cyclotomicPoint25D2 14)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T15 := savedNatural (cyclotomicPoint25D2 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T16 := savedNatural (cyclotomicPoint25D2 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T17 := savedNatural (cyclotomicPoint25D2 17)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T18 := savedNatural (cyclotomicPoint25D2 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T19 := savedNatural (cyclotomicPoint25D2 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T20 := savedNatural (cyclotomicPoint25D2 20)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T21 := savedNatural (cyclotomicPoint25D2 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T22 := savedNatural (cyclotomicPoint25D2 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T23 := savedNatural (cyclotomicPoint25D2 23)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T24 := savedNatural (cyclotomicPoint25D2 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T25 := savedNatural (cyclotomicPoint25D2 25)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T26 := savedNatural (cyclotomicPoint25D2 26)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T27 := savedNatural (cyclotomicPoint25D2 27)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T28 := savedNatural (cyclotomicPoint25D2 28)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T29 := savedNatural (cyclotomicPoint25D2 29)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T3 := savedNatural (cyclotomicPoint25D2 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T4 := savedNatural (cyclotomicPoint25D2 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T5 := savedNatural (cyclotomicPoint25D2 5)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T30 := savedNatural (cyclotomicPoint25D2 30)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T31 := savedNatural (cyclotomicPoint25D2 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T32 := savedNatural (cyclotomicPoint25D2 32)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T33 := savedNatural (cyclotomicPoint25D2 33)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T6 := savedNatural (cyclotomicPoint25D2 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T7 := savedNatural (cyclotomicPoint25D2 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T8 := savedNatural (cyclotomicPoint25D2 8)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T9 := savedNatural (cyclotomicPoint25D2 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T10 := savedNatural (cyclotomicPoint25D2 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue25D2T11 := savedNatural (cyclotomicPoint25D2 11)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def parameters25 : IntegerParameters := ⟨0x4006b079bb624006b079ac0f2bb90000c73a0c194006a4f611aa4006a4f604482b7f0000c7b4207c4006997314154006997306452b450000c82ef21640068df0fbe040068df0ef402b0b0000c8aac3934006826f925a4006826f83ae2ad10000c92757b8400676eed5c9400676eec71d2a970000c9a4b0f040066b6e8fd240066b6e7f352a5d0000ca228ee440065fefe72140065fefd5712a230000caa2463240065471ef7b40065471dfbb29e90000cb22cca8400648f4ad07400648f49cd929af0000cba424e840063d77e3d540063d77d2ab29750000cc260a83400631fc0c56400631fbfb2c293b0000cca90e7b40062681682f4006268156b329010000cd2d7f6840061b07bb5240061b07aadb28c70000cdb31a1240060f8e8aff40060f8e7b2d288d0000ce394b9440060417d44540060417c1df28530000cec283ae4005f8a19bb14005f8a18b1f28190000cf4c5aea4005ed2ba3884005ed2b93aa27df0000cfd682424005e1b62e004005e1b61d0f27a40000d0614ae94005d6427e094005d6426f3d276a0000d0ee53ed4005cacf525d4005cacf448a27300000d17c05114005bf5c688a4005bf5c5bc926f60000d20a0adc4005b3ea05554005b3e9f6a526bc0000d298bb264005a87976aa4005a87966cd26820000d329ccf740059d0a3a9d40059d0a2ac026480000d3bc9ec44005919b449f4005919b33b0260e0000d44fcb764005862cd6f54005862cc71825d40000d4e3af4740057abeadb540057abe9dd8259a0000d577ef5240056f51dfbf40056f51d11025600000d60e0355400563e5578c400563e549d425260000d6a476534005587a76bd4005587a6af224ec0000d73d2d3740054d10fd5940054d10ef6b24b20000d7d7d4dd400541a97fde400541a9730224780000d8754992400536429584400536428856243e0000d9138ff140052adcd43640052adcc6df24040000d9b3804340051f77a6eb40051f779a3923ca0000da5448ef400514135bab400514134f8223900000daf65a74400508b0408e400508b032cb23560000db9a2ab24004fd4dbd4c4004fd4daf7b231c0000dc3eddee4004f1ec216f4004f1ec143422e20000dce4ea4a4004e68b6faa4004e68b608422a80000dd8c557a4004db2bf6824004db2be681226e0000de359d8a4004cfce09674004cfcdfaae22340000dee148d44004c4715fca4004c4714f5d21fa0000df8ee9a84004b9164c644004b9163cec21c00000e03f0dbd4004adbc82ad4004adbc71ee21860000e0f141fc4004a263b42d4004a263a184214c0000e1a50a8c4004970b8c8c4004970b7af421120000e259e4a840048bb5623d40048bb550a520d80000e31207474004805f8d984004805f7d47209e0000e3cab8f64004750abdf44004750aac7720640000e4851d15400469b6f1fd400469b6e26a202a0000e5413bb440045e63d6b940045e63c70b1ff00000e5fe85ea4004531113db40045311051f1fb60000e6bc6751400447c00e21400447bfffd51f7c0000e77d4b1440043c7128d940043c7119b41f420000e841ec1f40043122a03c4004312290441f080000e9073054400425d4cd7f400425d4bf841ece0000e9cdbe1040041a8811ed40041a8805f61e940000ea96423c40040f3c71fc40040f3c64541e5a0000eb60c6e0400403f12fdf400403f122521e200000ec2bf89f4003f8a70aa04003f8a6fcf81de60000ecf938ae4003ed5e06354003ed5df6db1dac0000edc891d24003e216e9084003e216d7c81d720000ee9b82e94003d6d0f27f4003d6d0e1911d380000ef70ab6f4003cb8b60084003cb8b4e411cfe0000f04693c44003c046f87f4003c046e8331cc40000f11ec3b04003b503c1044003b503b2bb1c8a0000f1f947c74003a9c28b5c4003a9c27ea71c500000f2d7ca8940039e828fd740039e8282e51c160000f3b8c50a40039346535840039346459f1bdc0000f4a17dc54003880a83514003880a73631ba20000f58b1b3340037cd1467b40037cd137b51b680000f67a3a94400371995941400371994a461b2e0000f76c3429400366624d72400366623efe1af40000f8601e4d40035b2d0e1140035b2cfe8f1aba0000f95801d540034ff8b58c40034ff8a5691a800000fa51ee96400344c63250400344c6226d1a460000fb5007ea400339967d8a400339966e131a0c0000fc54a8bf40032e67bcdb40032e67ae5619d20000fd5b8a004003233977c740032339692c19980000fe638f384003180c286c4003180c1a71195e0000ff6de40640030ce0cf1c40030ce0bf8619240001007cf7a2400301b6f29f400301b6e1e218ea0001018fb7234002f68e15b54002f68e069418b0000102a4f7834002eb66bee34002eb66b14a1876000103be0f644002e03feaa24002e03fde81183c000104d875324002d51bb1894002d51ba3831802000105f990304002c9f7fef34002c9f7efe117c80001071c0c754002bed6f8cd4002bed6eac7178e00010845a2ec4002b3b8221c4002b3b81577175400010975293d4002a89a67de4002a89a5b6b171a00010aa7be7340029d7eee9a40029d7ee2d216e000010be0a1c0400292652db94002926521e916a600010d1e6bdf4002874c962b4002874c8aac166c00010e5f909c40027c35c3e540027c35b897163200010fa5dfcf40027120bbcf40027120b16215f8000110f184b44002660e24b54002660e1a6f15be000112448d8a40025afd6b1c40025afd606415840001139d599c40024fedf4d040024fedea3b154a000114fa1959400244df2088400244df1628151000011658dbaa400239d38a45400239d37e8d14d6000117c2068140022ec9f02540022ec9e5cc149c00011931bd55400223c52016400223c514cf146200011ab1b189400218c1b582400218c1abc8142800011c368ddf40020dbf02af40020dbef93e13ee00011dbdea63400202bdbd70400202bdb50813b400011f4a604a4001f7c1a3eb4001f7c19a75137a000120e9c7bb4001ecc962194001ecc95984134000012297dce44001e1d1e8374001e1d1e0aa13060001244901b14001d6dc05a84001d6dbfd4912cc0001260067b74001cbe8904b4001cbe886611292000127c188344001c0f5ec3b4001c0f5e14a125800012985ff894001b605c6cb4001b605bcfc121e00012b54c9684001ab182f604001ab18258c11e400012d2e61354001a02d35b14001a02d2d1811aa00012f134b2b40019546bcbd40019546b3c011700001310c541540018a612f7340018a61275311360001330996ea40017f7e73e640017f7e697c10fc00013513f6ef4001749da09e4001749d97a310c20001372776d0400169bdc7b7400169bdbd7410880001393fa57e40015edfe5f740015edfdcec104e00013b617249400154082492400154081a5f101400013da2498340014936dedd40014936d4410fda00014005e98840013e66b5ad40013e66accc0fa00001426fbf2940013398d20540013398c98f0f66000144e662d4400128cc1716400128cc0d9c0f2c00014763a10340011e054e2b40011e0545b50ef200014a0414214001133fc0164001133fb93e0eb800014cac0aae4001087df9704001087df1ca0e7e00014f6b965c4000fdc01a6e4000fdc0126e0e440001524468f94000f304eb104000f304e3ea0e0a0001552f1e344000e84de2344000e84ddbb80dd0000158365cce4000dd9b29324000dd9b23c90d9600015b5c69564000d2e9eb7e4000d2e9e5110d5c00015e8d47a64000c8405cbb4000c84057530d22000161f8ea714000bd986a964000bd9863940ce80001657155b04000b2f56b364000b2f566700cae0001691271d04000a855dcdb4000a855d6620c7400016cd0d15840009dc33b1a40009dc334760c3a00017105ed6b4000933496734000933490f30c00000175629065400088a80010400088a7f9dd0bc6000179d4128840007e1fa12740007e1f9abd0b8c00017e71c17c400073996cbb4000739966a20b5200018326d6c240006917b0ab40006917abdb0b180001880d9dbb40005e9f7d7940005e9f791f0ade00018d652eae4000542f040a4000542efed60aa40001931f9bd8400049c40209400049c3fc970a6a0001992448dd40003f61be3340003f61b83a0a3000019fa79763400035028eca40003502889009f60001a659dd4f40002aa9c92240002aa9c490088a0001ad727b774000205b66354000205b625f071e0001b53dc8a840001610b4fd40001610b10105b20001bd4cb90040000bd1e27140000bd1deca04460001c64533a7400001a05c94400001a0596102da0001d062d9313ffff778af0d3ffff778ad18016d0001db7164764000000000013fffffffffff016d000000000000⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private noncomputable def parameters25_correctCertificate : PLift (parameters25.Agrees slope25 (fun k => allowance25 k+1) offset25) :=
  ⟨by
  unfold IntegerParameters.Agrees
  decide +kernel⟩

theorem parameters25_correct : parameters25.Agrees slope25 (fun k => allowance25 k+1) offset25 := parameters25_correctCertificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicSamples25D2 : ℕ → ℕ
  | 0 => cyclotomicValue25D2T0.val
  | 1 => cyclotomicValue25D2T1.val
  | 2 => cyclotomicValue25D2T2.val
  | 3 => cyclotomicValue25D2T3.val
  | 4 => cyclotomicValue25D2T4.val
  | 5 => cyclotomicValue25D2T5.val
  | 6 => cyclotomicValue25D2T6.val
  | 7 => cyclotomicValue25D2T7.val
  | 8 => cyclotomicValue25D2T8.val
  | 9 => cyclotomicValue25D2T9.val
  | 10 => cyclotomicValue25D2T10.val
  | 11 => cyclotomicValue25D2T11.val
  | 12 => cyclotomicValue25D2T12.val
  | 13 => cyclotomicValue25D2T13.val
  | 14 => cyclotomicValue25D2T14.val
  | 15 => cyclotomicValue25D2T15.val
  | 16 => cyclotomicValue25D2T16.val
  | 17 => cyclotomicValue25D2T17.val
  | 18 => cyclotomicValue25D2T18.val
  | 19 => cyclotomicValue25D2T19.val
  | 20 => cyclotomicValue25D2T20.val
  | 21 => cyclotomicValue25D2T21.val
  | 22 => cyclotomicValue25D2T22.val
  | 23 => cyclotomicValue25D2T23.val
  | 24 => cyclotomicValue25D2T24.val
  | 25 => cyclotomicValue25D2T25.val
  | 26 => cyclotomicValue25D2T26.val
  | 27 => cyclotomicValue25D2T27.val
  | 28 => cyclotomicValue25D2T28.val
  | 29 => cyclotomicValue25D2T29.val
  | 30 => cyclotomicValue25D2T30.val
  | 31 => cyclotomicValue25D2T31.val
  | 32 => cyclotomicValue25D2T32.val
  | 33 => cyclotomicValue25D2T33.val
  | _ => 0

private theorem storedPoints25D2 : ∀ t : Fin 34, cyclotomicSamples25D2 t.val = cyclotomicPoint25D2 t.val :=
  fun
    | ⟨0, _⟩ => cyclotomicValue25D2T0.property
    | ⟨1, _⟩ => cyclotomicValue25D2T1.property
    | ⟨2, _⟩ => cyclotomicValue25D2T2.property
    | ⟨3, _⟩ => cyclotomicValue25D2T3.property
    | ⟨4, _⟩ => cyclotomicValue25D2T4.property
    | ⟨5, _⟩ => cyclotomicValue25D2T5.property
    | ⟨6, _⟩ => cyclotomicValue25D2T6.property
    | ⟨7, _⟩ => cyclotomicValue25D2T7.property
    | ⟨8, _⟩ => cyclotomicValue25D2T8.property
    | ⟨9, _⟩ => cyclotomicValue25D2T9.property
    | ⟨10, _⟩ => cyclotomicValue25D2T10.property
    | ⟨11, _⟩ => cyclotomicValue25D2T11.property
    | ⟨12, _⟩ => cyclotomicValue25D2T12.property
    | ⟨13, _⟩ => cyclotomicValue25D2T13.property
    | ⟨14, _⟩ => cyclotomicValue25D2T14.property
    | ⟨15, _⟩ => cyclotomicValue25D2T15.property
    | ⟨16, _⟩ => cyclotomicValue25D2T16.property
    | ⟨17, _⟩ => cyclotomicValue25D2T17.property
    | ⟨18, _⟩ => cyclotomicValue25D2T18.property
    | ⟨19, _⟩ => cyclotomicValue25D2T19.property
    | ⟨20, _⟩ => cyclotomicValue25D2T20.property
    | ⟨21, _⟩ => cyclotomicValue25D2T21.property
    | ⟨22, _⟩ => cyclotomicValue25D2T22.property
    | ⟨23, _⟩ => cyclotomicValue25D2T23.property
    | ⟨24, _⟩ => cyclotomicValue25D2T24.property
    | ⟨25, _⟩ => cyclotomicValue25D2T25.property
    | ⟨26, _⟩ => cyclotomicValue25D2T26.property
    | ⟨27, _⟩ => cyclotomicValue25D2T27.property
    | ⟨28, _⟩ => cyclotomicValue25D2T28.property
    | ⟨29, _⟩ => cyclotomicValue25D2T29.property
    | ⟨30, _⟩ => cyclotomicValue25D2T30.property
    | ⟨31, _⟩ => cyclotomicValue25D2T31.property
    | ⟨32, _⟩ => cyclotomicValue25D2T32.property
    | ⟨33, _⟩ => cyclotomicValue25D2T33.property
    | ⟨k+34, hk⟩ => False.elim (by change k+34 < 34 at hk; omega)

noncomputable def cyclotomicProduct25D2 : GridRow grid25 2 :=
  GroupProduct.signedRow (grid:=grid25) (a:=1) (b:=1) Cyclotomic25.plan row25_1 row25_1 true (fun _ => rfl) cyclotomicSamples25D2 (fun t ht => storedPoints25D2 ⟨t,ht⟩)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionSpec25 : RegionSpec 262144 where
  layout := bandLayout262144
  width := 100
  phi := 20
  error := 364
  parameters := parameters25
  slope := slope25
  budget := fun k => allowance25 k+1
  offset := offset25
  agrees := parameters25_correct
  positive := by decide
  small := by decide
  wide := by decide
  thin := by decide

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn25D2C18 := savedNatural (GroupProduct.signedResult Cyclotomic25.plan (26*gridSpan grid25 2) 18 cyclotomicSamples25D2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicColumn25D2C19 := savedNatural (GroupProduct.signedResult Cyclotomic25.plan (26*gridSpan grid25 2) 19 cyclotomicSamples25D2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry25P0S2 : regionSpec25.fullGeometry 0 2 :=
  geo262144_0_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry25P1S0 : regionSpec25.fullGeometry 1 0 :=
  geo262144_1_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry25P1S2 : regionSpec25.fullGeometry 1 2 :=
  geo262144_1_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry25P2S0 : regionSpec25.fullGeometry 2 0 :=
  geo262144_2_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry25P2S2 : regionSpec25.fullGeometry 2 2 :=
  geo262144_2_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry25P3S2 : regionSpec25.fullGeometry 3 2 :=
  geo262144_3_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock25P1S2G1Details
end SourceIntervalBlock25P1S2G1Details
open SourceIntervalBlock25P1S2G1Details

private noncomputable def SourceIntervalBlock25P1S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec25.evaluateLocal 1 2 u regionGeometry25P1S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P1S2G1False : TargetPiece regionSpec25.width (regionSpec25.cell 1 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P1S2G1True : TargetPiece regionSpec25.width (regionSpec25.cell 1 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock25P1S2G3Details
end SourceIntervalBlock25P1S2G3Details
open SourceIntervalBlock25P1S2G3Details

private noncomputable def SourceIntervalBlock25P1S2G3Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85363) :=
  regionSpec25.evaluateLocal 1 2 u regionGeometry25P1S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G3Details.partFalse0 := (block false 85312 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G3Details.partFalse1 := (block false 85344 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G3Details.partFalse2 := (block false 85360 1 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G3Details.partFalse3 := (block false 85362 0 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P1S2G3False : TargetPiece regionSpec25.width (regionSpec25.cell 1 2 false) 85312 51 :=
  ((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G3Details.partTrue0 := (block true 85312 5 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G3Details.partTrue1 := (block true 85344 4 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G3Details.partTrue2 := (block true 85360 1 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P1S2G3Details.partTrue3 := (block true 85362 0 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P1S2G3True : TargetPiece regionSpec25.width (regionSpec25.cell 1 2 true) 85312 51 :=
  ((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceIntervalBlock25P3S2G1Details
end SourceIntervalBlock25P3S2G1Details
open SourceIntervalBlock25P3S2G1Details

private noncomputable def SourceIntervalBlock25P3S2G1Details.block (u : Bool) (a d : ℕ) (h : a+2^d ≤ 85362) :=
  regionSpec25.evaluateLocal 3 2 u regionGeometry25P3S2 d a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partFalse0 := (block false 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partFalse1 := (block false 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partFalse2 := (block false 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partFalse3 := (block false 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partFalse4 := (block false 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partFalse5 := (block false 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partFalse6 := (block false 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partFalse7 := (block false 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P3S2G1False : TargetPiece regionSpec25.width (regionSpec25.cell 3 2 false) 32768 32768 :=
  (((partFalse0).join (partFalse1)).join ((partFalse2).join (partFalse3))).join (((partFalse4).join (partFalse5)).join ((partFalse6).join (partFalse7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partTrue0 := (block true 32768 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partTrue1 := (block true 36864 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partTrue2 := (block true 40960 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partTrue3 := (block true 45056 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partTrue4 := (block true 49152 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partTrue5 := (block true 53248 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partTrue6 := (block true 57344 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceIntervalBlock25P3S2G1Details.partTrue7 := (block true 61440 12 (by decide)).withValue (by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def intervalBlock25P3S2G1True : TargetPiece regionSpec25.width (regionSpec25.cell 3 2 true) 32768 32768 :=
  (((partTrue0).join (partTrue1)).join ((partTrue2).join (partTrue3))).join (((partTrue4).join (partTrue5)).join ((partTrue6).join (partTrue7)))


end Goldbach.SmallCompositeAP
end

import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P04 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private abbrev wE : WitRunTree := .empty

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private abbrev wL := WitRunTree.leaf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private abbrev wB := WitRunTree.branch

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c12_fw : WitRunTree := (wL [1432593,1399840,1334304,1268768,1203232,1137696,1072160,1006624,941088,875552,810016,744480,678935])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c12_sw : WitRunTree := (wL [1338912,1207840,1076768,945696,814624,683552,552480,421408,290336,159264,28167])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c12 : CoarseCellCertDP := ⟨27392, 27776, 16, 16, 152, 544, 959, 833, 276, 852, 12739359, ⟨34815925235,5924⟩, ⟨54647066519,(-5955)⟩, ⟨14968924461,(-5950)⟩, 2925762, 2, 1, cc5_c12_fw, cc5_c12_sw, 5507246734, 2041186937, 3908783933, (⟨14394779597,5845⟩, ⟨19407041853,5849⟩), (⟨23547304328,2921⟩, ⟨31746475696,2925⟩), (⟨62063846320,(-7)⟩, ⟨83674477609,(-3)⟩), [⟨4, ⟨93402025701,(-11)⟩, ⟨23636258231,1253⟩, ⟨61287207924,(-11)⟩, ⟨21222705685,2741⟩, 96⟩, ⟨2, ⟨93402025701,(-11)⟩, ⟨23636258231,1253⟩, ⟨61287207924,(-11)⟩, ⟨21222705685,2741⟩, 97⟩, ⟨4, ⟨49704379838,(-11)⟩, ⟨16068149170,1607⟩, ⟨48183154380,(-11)⟩, ⟨31369126531,2373⟩, 98⟩, ⟨2, ⟨49704379838,(-11)⟩, ⟨16068149170,1607⟩, ⟨48183154380,(-11)⟩, ⟨31369126531,2373⟩, 99⟩, ⟨4, ⟨39448998923,(-11)⟩, ⟨31268441250,1879⟩, ⟨39368859954,(-11)⟩, ⟨22677002817,2196⟩, 100⟩, ⟨2, ⟨39448998923,(-11)⟩, ⟨31268441250,1879⟩, ⟨39368859954,(-11)⟩, ⟨22677002817,2196⟩, 101⟩, ⟨6, ⟨30214478947,(-11)⟩, ⟨11114716754,2060⟩, ⟨30214478947,(-11)⟩, ⟨11114716754,2060⟩, 102⟩, ⟨2, ⟨30214478947,(-11)⟩, ⟨11114716754,2060⟩, ⟨30214478947,(-11)⟩, ⟨11114716754,2060⟩, 103⟩], 1, 26436134⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c12_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c12 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c13_fw : WitRunTree := (wL [1448973,1424416,1358880,1293344,1227808,1162272,1096736,1031200,965664,900128,834592,769056,703519])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c13_sw : WitRunTree := (wL [1322528,1191456,1060384,929312,798240,667168,536096,405024,273952,142880,11779])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c13 : CoarseCellCertDP := ⟨27776, 28160, 16, 16, 156, 552, 959, 845, 280, 864, 14051867, ⟨86601810075,6007⟩, ⟨23137027428,(-6038)⟩, ⟨64265407384,(-6034)⟩, 2850741, 2, 1, cc5_c13_fw, cc5_c13_sw, 5571428938, 2040391327, 3848968119, (⟨34893581264,5928⟩, ⟨47713483021,5932⟩), (⟨11761446696,2963⟩, ⟨16082602213,2967⟩), (⟨62963371059,(-7)⟩, ⟨86096113587,(-3)⟩), [⟨4, ⟨92909336108,(-11)⟩, ⟨59335397448,1274⟩, ⟨61119604188,(-11)⟩, ⟨11726542993,2776⟩, 104⟩, ⟨2, ⟨92909336108,(-11)⟩, ⟨59335397448,1274⟩, ⟨61119604188,(-11)⟩, ⟨11726542993,2776⟩, 105⟩, ⟨4, ⟨49558247296,(-11)⟩, ⟨16597752778,1632⟩, ⟨48008222911,(-11)⟩, ⟨30632120134,2404⟩, 106⟩, ⟨2, ⟨49558247296,(-11)⟩, ⟨16597752778,1632⟩, ⟨48008222911,(-11)⟩, ⟨30632120134,2404⟩, 107⟩, ⟨4, ⟨39354235020,(-11)⟩, ⟨19449505404,1907⟩, ⟨39182830233,(-11)⟩, ⟨34523737179,2225⟩, 108⟩, ⟨2, ⟨39354235020,(-11)⟩, ⟨19449505404,1907⟩, ⟨39182830233,(-11)⟩, ⟨34523737179,2225⟩, 109⟩, ⟨6, ⟨30004367116,(-11)⟩, ⟨68819989641,2087⟩, ⟨30004367116,(-11)⟩, ⟨68819989641,2087⟩, 110⟩, ⟨2, ⟨30004367116,(-11)⟩, ⟨68819989641,2087⟩, ⟨30004367116,(-11)⟩, ⟨68819989641,2087⟩, 111⟩], 1, 40994405⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c13_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c13 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c14_fw : WitRunTree := (wL [1465354,1446944,1381408,1315872,1250336,1184800,1119264,1053728,988192,922656,857120,791584,726048,660486])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c14_sw : WitRunTree := (wL [1306144,1175072,1044000,912928,781856,650784,519712,388640,257568,126495])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c14 : CoarseCellCertDP := ⟨28160, 28608, 16, 16, 160, 560, 959, 857, 284, 876, 15485681, ⟨21527519917,6091⟩, ⟨97895482393,(-6122)⟩, ⟨27567367842,(-6117)⟩, 2779471, 2, 1, cc5_c14_fw, cc5_c14_sw, 5633803186, 2039644136, 3848769422, (⟨84583581515,6011⟩, ⟨11728359413,6016⟩), (⟨58734333728,3004⟩, ⟨81441027148,3008⟩), (⟨63862955208,(-7)⟩, ⟨88552373692,(-3)⟩), [⟨4, ⟨92434589273,(-11)⟩, ⟨14897763752,1296⟩, ⟨61157470664,(-11)⟩, ⟨57770914908,2817⟩, 112⟩, ⟨2, ⟨92434589273,(-11)⟩, ⟨14897763752,1296⟩, ⟨61157470664,(-11)⟩, ⟨57770914908,2817⟩, 113⟩, ⟨4, ⟨49416288975,(-11)⟩, ⟨17146111306,1657⟩, ⟨48132992760,(-11)⟩, ⟨26746701505,2442⟩, 114⟩, ⟨2, ⟨49416288975,(-11)⟩, ⟨17146111306,1657⟩, ⟨48132992760,(-11)⟩, ⟨26746701505,2442⟩, 115⟩, ⟨4, ⟨39262027584,(-11)⟩, ⟨12098642738,1935⟩, ⟨39391701741,(-11)⟩, ⟨47176708447,2261⟩, 116⟩, ⟨2, ⟨39262027584,(-11)⟩, ⟨12098642738,1935⟩, ⟨39391701741,(-11)⟩, ⟨47176708447,2261⟩, 117⟩, ⟨6, ⟨30341093669,(-11)⟩, ⟨38558480922,2122⟩, ⟨30341093669,(-11)⟩, ⟨38558480922,2122⟩, 118⟩, ⟨2, ⟨30341093669,(-11)⟩, ⟨38558480922,2122⟩, ⟨30341093669,(-11)⟩, ⟨38558480922,2122⟩, 119⟩], 1, 14810700⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c14_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c14 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p04_l0 : List CoarseCellCertDP := [cc5_c12]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p04_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 27392 27776 cc5_p04_l0 = true := checkCoarseListDP_singleton rfl rfl cc5_c12_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p04_s1 : List CoarseCellCertDP := [cc5_c13]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p04_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 27776 28160 cc5_p04_s1 = true := checkCoarseListDP_singleton rfl rfl cc5_c13_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p04_l1 : List CoarseCellCertDP := cc5_p04_l0 ++ cc5_p04_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p04_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 27392 28160 cc5_p04_l1 = true := checkCoarseListDP_append cc5_p04_l0_ok cc5_p04_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p04_s2 : List CoarseCellCertDP := [cc5_c14]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p04_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 28160 28608 cc5_p04_s2 = true := checkCoarseListDP_singleton rfl rfl cc5_c14_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p04_l2 : List CoarseCellCertDP := cc5_p04_l1 ++ cc5_p04_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p04_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 27392 28608 cc5_p04_l2 = true := checkCoarseListDP_append cc5_p04_l1_ok cc5_p04_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_p04_cells : List CoarseCellCertDP := cc5_p04_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_p04_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 27392 28608 cc5_p04_cells = true := cc5_p04_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

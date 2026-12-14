import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P04 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc1_c12_fw : WitRunTree := (wB (wB (wL [1369120,1303584,1238048,1172512,1106976,1041440,975904,910365]) (wL [847874,847362,842754,835586,835074,830466,823298,822786,818178])) (wB (wL [811010,810498,805890,798722,798210,793602,786434,785922,781314]) (wL [774146,773634,769026,761858,761346,757250,750624,685088,619523])))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c12_sw : WitRunTree := (wL [1355296,1224224,1093152,962080,831008,699936,568864,437792,306720,175648,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c12 : CoarseCellCertDP := ⟨6512, 6608, 4, 4, 148, 516, 959, 792, 260, 817, 20968861, ⟨16799901433,1391⟩, ⟨14611964344,(-1421)⟩, ⟨95153111804,(-1418)⟩, 11843725, 2, 1, cc1_c12_fw, cc1_c12_sw, 5692308035, 1971852487, 3880329305, (⟨62177088216,1372⟩, ⟨19797184888,1376⟩), (⟨36986336985,684⟩, ⟨11776449697,688⟩), (⟨14832902166,(-7)⟩, ⟨47227960497,(-4)⟩), [⟨4, ⟨92266205363,(-11)⟩, ⟨93689990063,290⟩, ⟨61370165855,(-11)⟩, ⟨65531733325,642⟩, 96⟩, ⟨2, ⟨92266205363,(-11)⟩, ⟨93689990063,290⟩, ⟨61370165855,(-11)⟩, ⟨65531733325,642⟩, 97⟩, ⟨4, ⟨49365667574,(-11)⟩, ⟨64071900252,373⟩, ⟨48468453947,(-11)⟩, ⟨25760487722,556⟩, 98⟩, ⟨2, ⟨49365667574,(-11)⟩, ⟨64071900252,373⟩, ⟨48468453947,(-11)⟩, ⟨25760487722,556⟩, 99⟩, ⟨4, ⟨39229111194,(-11)⟩, ⟨43151787938,437⟩, ⟨39848621947,(-11)⟩, ⟨59239610325,514⟩, 100⟩, ⟨2, ⟨39229111194,(-11)⟩, ⟨43151787938,437⟩, ⟨39848621947,(-11)⟩, ⟨59239610325,514⟩, 101⟩, ⟨6, ⟨30986267039,(-11)⟩, ⟨50037347233,482⟩, ⟨30986267039,(-11)⟩, ⟨50037347233,482⟩, 102⟩, ⟨2, ⟨30986267039,(-11)⟩, ⟨50037347233,482⟩, ⟨30986267039,(-11)⟩, ⟨50037347233,482⟩, 103⟩], 1, 42912157⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c12_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c12 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c13_fw : WitRunTree := (wB (wB (wL [1393696,1328160,1262624,1197088,1131552,1066016,1000480,934944,869382]) (wL [854018,853506,848898,841730,841218,836610,829442,828930,824322])) (wB (wL [817154,816642,812034,804866,804354,799746,792578,792066,787458]) (wL [780290,779778,775170,768002,767490,762882,756768,691232,625666])))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c13_sw : WitRunTree := (wL [1355296,1224224,1093152,962080,831008,699936,568864,437792,306720,175648,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c13 : CoarseCellCertDP := ⟨6608, 6704, 4, 4, 148, 524, 959, 804, 264, 829, 19822696, ⟨82204279309,1411⟩, ⟨20824446760,(-1442)⟩, ⟨13760794419,(-1438)⟩, 11843725, 2, 1, cc1_c13_fw, cc1_c13_sw, 5606060956, 1973029583, 3917407763, (⟨43628020780,1393⟩, ⟨14100576317,1397⟩), (⟨99480875023,694⟩, ⟨32152218808,698⟩), (⟨15061105163,(-7)⟩, ⟨48677491887,(-4)⟩), [⟨4, ⟨92934810734,(-11)⟩, ⟨53349858960,294⟩, ⟨61406536257,(-11)⟩, ⟨17369068379,653⟩, 104⟩, ⟨2, ⟨92934810734,(-11)⟩, ⟨53349858960,294⟩, ⟨61406536257,(-11)⟩, ⟨17369068379,653⟩, 105⟩, ⟨4, ⟨49565832819,(-11)⟩, ⟨23302062687,379⟩, ⟨48425083800,(-11)⟩, ⟨90673566694,564⟩, 106⟩, ⟨2, ⟨49565832819,(-11)⟩, ⟨23302062687,379⟩, ⟨48425083800,(-11)⟩, ⟨90673566694,564⟩, 107⟩, ⟨4, ⟨39359157931,(-11)⟩, ⟨38472272053,444⟩, ⟨39730563878,(-11)⟩, ⟨25995998086,522⟩, 108⟩, ⟨2, ⟨39359157931,(-11)⟩, ⟨38472272053,444⟩, ⟨39730563878,(-11)⟩, ⟨25995998086,522⟩, 109⟩, ⟨6, ⟨30759745546,(-11)⟩, ⟨44138692779,489⟩, ⟨30759745546,(-11)⟩, ⟨44138692779,489⟩, 110⟩, ⟨2, ⟨30759745546,(-11)⟩, ⟨44138692779,489⟩, ⟨30759745546,(-11)⟩, ⟨44138692779,489⟩, 111⟩], 1, 41169298⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c13_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c13 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c14_fw : WitRunTree := (wB (wB (wL [1410080,1344544,1279008,1213472,1147936,1082400,1016864,951328]) (wL [885774,854018,853506,848898,841730,841218,836610,829442,828930])) (wB (wL [824322,817154,816642,812034,804866,804354,799746,792578,792066]) (wL [787458,780290,779778,775170,768002,767490,763394,756768,691230])))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c14_sw : WitRunTree := (wL [1338912,1207840,1076768,945696,814624,683552,552480,421408,290336,159252,74754,69137])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c14 : CoarseCellCertDP := ⟨6704, 6816, 4, 4, 152, 532, 959, 816, 268, 841, 21580080, ⟨66820854014,1432⟩, ⟨30480376527,(-1463)⟩, ⟨20434044425,(-1459)⟩, 11532045, 2, 1, cc1_c14_fw, cc1_c14_sw, 5671642136, 1974225316, 3915962286, (⟨30612630018,1414⟩, ⟨10040942646,1418⟩), (⟨26750886342,705⟩, ⟨87742907202,708⟩), (⟨15289308890,(-7)⟩, ⟨50148933160,(-4)⟩), [⟨4, ⟨92434589273,(-11)⟩, ⟨11893163509,300⟩, ⟨61441776741,(-11)⟩, ⟨46035541457,663⟩, 112⟩, ⟨2, ⟨92434589273,(-11)⟩, ⟨11893163509,300⟩, ⟨61441776741,(-11)⟩, ⟨46035541457,663⟩, 113⟩, ⟨4, ⟨49416288975,(-11)⟩, ⟨41679512048,385⟩, ⟨48548553460,(-11)⟩, ⟨27770141804,574⟩, 114⟩, ⟨2, ⟨49416288975,(-11)⟩, ⟨41679512048,385⟩, ⟨48548553460,(-11)⟩, ⟨27770141804,574⟩, 115⟩, ⟨4, ⟨39262027584,(-11)⟩, ⟨34102519904,451⟩, ⟨39938337535,(-11)⟩, ⟨28216099238,531⟩, 116⟩, ⟨2, ⟨39262027584,(-11)⟩, ⟨34102519904,451⟩, ⟨39938337535,(-11)⟩, ⟨28216099238,531⟩, 117⟩, ⟨6, ⟨31092847200,(-11)⟩, ⟨21646458793,498⟩, ⟨31092847200,(-11)⟩, ⟨21646458793,498⟩, 118⟩, ⟨2, ⟨31092847200,(-11)⟩, ⟨21646458793,498⟩, ⟨31092847200,(-11)⟩, ⟨21646458793,498⟩, 119⟩], 1, 14435508⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c14_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c14 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p04_l0 : List CoarseCellCertDP := [cc1_c12]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p04_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6512 6608 cc1_p04_l0 = true := checkCoarseListDP_singleton rfl rfl cc1_c12_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p04_s1 : List CoarseCellCertDP := [cc1_c13]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p04_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6608 6704 cc1_p04_s1 = true := checkCoarseListDP_singleton rfl rfl cc1_c13_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p04_l1 : List CoarseCellCertDP := cc1_p04_l0 ++ cc1_p04_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p04_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6512 6704 cc1_p04_l1 = true := checkCoarseListDP_append cc1_p04_l0_ok cc1_p04_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p04_s2 : List CoarseCellCertDP := [cc1_c14]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p04_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6704 6816 cc1_p04_s2 = true := checkCoarseListDP_singleton rfl rfl cc1_c14_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p04_l2 : List CoarseCellCertDP := cc1_p04_l1 ++ cc1_p04_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p04_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6512 6816 cc1_p04_l2 = true := checkCoarseListDP_append cc1_p04_l1_ok cc1_p04_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_p04_cells : List CoarseCellCertDP := cc1_p04_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_p04_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6512 6816 cc1_p04_cells = true := cc1_p04_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

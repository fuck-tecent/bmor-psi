import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P04 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc3_c12_fw : WitRunTree := (wL [1479712,1414176,1348640,1283104,1217557,1172512,1106976,1041440,975904,910368,844832,779296,713755])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c12_sw : WitRunTree := (wL [1306144,1175072,1044000,912928,781856,650784,519712,388640,257568,126495])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c12 : CoarseCellCertDP := ⟨14112, 14336, 8, 8, 160, 560, 959, 859, 284, 882, 28661505, ⟨11310713453,3041⟩, ⟨14764471853,(-3071)⟩, ⟨20835622679,(-3067)⟩, 5622737, 2, 1, cc3_c12_fw, cc3_c12_sw, 5633803186, 2057222519, 3888580865, (⟨74523522138,3004⟩, ⟨51734229069,3008⟩), (⟨86179399625,1500⟩, ⟨59825739220,1504⟩), (⟨31568705816,(-7)⟩, ⟨21914995578,(-3)⟩), [⟨4, ⟨92434589273,(-11)⟩, ⟨98677991323,642⟩, ⟨61357774471,(-11)⟩, ⟨14950375710,1407⟩, 96⟩, ⟨2, ⟨92434589273,(-11)⟩, ⟨98677991323,642⟩, ⟨61357774471,(-11)⟩, ⟨14950375710,1407⟩, 97⟩, ⟨4, ⟨49416288975,(-11)⟩, ⟨24477123800,823⟩, ⟨48425964038,(-11)⟩, ⟨28618350674,1219⟩, 98⟩, ⟨2, ⟨49416288975,(-11)⟩, ⟨24477123800,823⟩, ⟨48425964038,(-11)⟩, ⟨28618350674,1219⟩, 99⟩, ⟨4, ⟨39262027584,(-11)⟩, ⟨18327245158,962⟩, ⟨39777393291,(-11)⟩, ⟨10913157155,1129⟩, 100⟩, ⟨2, ⟨39262027584,(-11)⟩, ⟨18327245158,962⟩, ⟨39777393291,(-11)⟩, ⟨10913157155,1129⟩, 101⟩, ⟨6, ⟨30872363434,(-11)⟩, ⟨27590963304,1059⟩, ⟨30872363434,(-11)⟩, ⟨27590963304,1059⟩, 102⟩, ⟨2, ⟨30872363434,(-11)⟩, ⟨27590963304,1059⟩, ⟨30872363434,(-11)⟩, ⟨27590963304,1059⟩, 103⟩], 1, 10100984⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c12_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c12 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c13_fw : WitRunTree := (wL [1508384,1442848,1377312,1311776,1246240,1180674,1174560,1109024,1043488,977952,912416,846880,781344,715798])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c13_sw : WitRunTree := (wL [1306144,1175072,1044000,912928,781856,650784,519712,388640,257568,126495])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c13 : CoarseCellCertDP := ⟨14336, 14528, 8, 8, 160, 568, 959, 872, 288, 896, 27443836, ⟨49485285358,3089⟩, ⟨33747059954,(-3120)⟩, ⟨48379785148,(-3116)⟩, 5622737, 2, 1, cc3_c13_fw, cc3_c13_sw, 5555555931, 2043594683, 3905609582, (⟨10937535870,3050⟩, ⟨77065877741,3053⟩), (⟨33480415934,1523⟩, ⟨23590301068,1527⟩), (⟨32013348286,(-7)⟩, ⟨22556605203,(-3)⟩), [⟨4, ⟨93050480359,(-11)⟩, ⟨31747757285,650⟩, ⟨61391515074,(-11)⟩, ⟨10496052415,1428⟩, 104⟩, ⟨2, ⟨93050480359,(-11)⟩, ⟨31747757285,650⟩, ⟨61391515074,(-11)⟩, ⟨10496052415,1428⟩, 105⟩, ⟨4, ⟨49600234698,(-11)⟩, ⟨32233890378,834⟩, ⟨48386503532,(-11)⟩, ⟨35491256429,1236⟩, 106⟩, ⟨2, ⟨49600234698,(-11)⟩, ⟨32233890378,834⟩, ⟨48386503532,(-11)⟩, ⟨35491256429,1236⟩, 107⟩, ⟨4, ⟨39381479061,(-11)⟩, ⟨14515764356,976⟩, ⟨39669247536,(-11)⟩, ⟨21083068295,1144⟩, 108⟩, ⟨2, ⟨39381479061,(-11)⟩, ⟨14515764356,976⟩, ⟨39669247536,(-11)⟩, ⟨21083068295,1144⟩, 109⟩, ⟨6, ⟨30664156764,(-11)⟩, ⟨21639709822,1073⟩, ⟨30664156764,(-11)⟩, ⟨21639709822,1073⟩, 110⟩, ⟨2, ⟨30664156764,(-11)⟩, ⟨21639709822,1073⟩, ⟨30664156764,(-11)⟩, ⟨21639709822,1073⟩, 111⟩], 1, 41948942⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c13_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c13 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c14_fw : WitRunTree := (wL [1524768,1459232,1393696,1328160,1262624,1197059,1188896,1123360,1057824,992288,926752,861216,795680,730137])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c14_sw : WitRunTree := (wL [1289760,1158688,1027616,896544,765472,634400,503328,372256,241184,110107])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c14 : CoarseCellCertDP := ⟨14528, 14752, 8, 8, 164, 576, 959, 884, 292, 908, 29438023, ⟨24969389789,3131⟩, ⟨70257004749,(-3162)⟩, ⟨10206937650,(-3157)⟩, 5485596, 2, 1, cc3_c14_fw, cc3_c14_sw, 5616438737, 2044692320, 3904054890, (⟨53850501608,3091⟩, ⟨38460028249,3095⟩), (⟨23818626291,1544⟩, ⟨17011262898,1548⟩), (⟨32458005833,(-7)⟩, ⟨23181507766,(-3)⟩), [⟨4, ⟨92585835510,(-11)⟩, ⟨15869199362,661⟩, ⟨61424287257,(-11)⟩, ⟨73687342899,1448⟩, 112⟩, ⟨2, ⟨92585835510,(-11)⟩, ⟨15869199362,661⟩, ⟨61424287257,(-11)⟩, ⟨73687342899,1448⟩, 113⟩, ⟨4, ⟨49461637003,(-11)⟩, ⟨10346144932,847⟩, ⟨48501225336,(-11)⟩, ⟨33199597141,1255⟩, 114⟩, ⟨2, ⟨49461637003,(-11)⟩, ⟨10346144932,847⟩, ⟨48501225336,(-11)⟩, ⟨33199597141,1255⟩, 115⟩, ⟨4, ⟨39291498992,(-11)⟩, ⟨11435888307,990⟩, ⟨39862435501,(-11)⟩, ⟨24699839411,1162⟩, 116⟩, ⟨2, ⟨39291498992,(-11)⟩, ⟨11435888307,990⟩, ⟨39862435501,(-11)⟩, ⟨24699839411,1162⟩, 117⟩, ⟨6, ⟨30974407743,(-11)⟩, ⟨51452051241,1090⟩, ⟨30974407743,(-11)⟩, ⟨51452051241,1090⟩, 118⟩, ⟨2, ⟨30974407743,(-11)⟩, ⟨51452051241,1090⟩, ⟨30974407743,(-11)⟩, ⟨51452051241,1090⟩, 119⟩], 1, 17065965⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c14_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c14 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p04_l0 : List CoarseCellCertDP := [cc3_c12]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p04_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14112 14336 cc3_p04_l0 = true := checkCoarseListDP_singleton rfl rfl cc3_c12_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p04_s1 : List CoarseCellCertDP := [cc3_c13]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p04_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14336 14528 cc3_p04_s1 = true := checkCoarseListDP_singleton rfl rfl cc3_c13_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p04_l1 : List CoarseCellCertDP := cc3_p04_l0 ++ cc3_p04_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p04_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14112 14528 cc3_p04_l1 = true := checkCoarseListDP_append cc3_p04_l0_ok cc3_p04_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p04_s2 : List CoarseCellCertDP := [cc3_c14]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p04_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14528 14752 cc3_p04_s2 = true := checkCoarseListDP_singleton rfl rfl cc3_c14_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p04_l2 : List CoarseCellCertDP := cc3_p04_l1 ++ cc3_p04_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p04_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14112 14752 cc3_p04_l2 = true := checkCoarseListDP_append cc3_p04_l1_ok cc3_p04_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_p04_cells : List CoarseCellCertDP := cc3_p04_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_p04_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14112 14752 cc3_p04_cells = true := cc3_p04_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

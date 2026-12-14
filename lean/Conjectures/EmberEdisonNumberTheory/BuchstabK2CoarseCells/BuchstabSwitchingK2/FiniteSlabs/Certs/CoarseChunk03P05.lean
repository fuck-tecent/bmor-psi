import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P05 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc3_c15_fw : WitRunTree := (wL [1553440,1487904,1422368,1356832,1291296,1225744,1190944,1125408,1059872,994336,928800,863264,797728,732180])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c15_sw : WitRunTree := (wL [1289760,1158688,1027616,896544,765472,634400,503328,372256,241184,110107])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c15 : CoarseCellCertDP := ⟨14752, 14976, 8, 8, 164, 584, 959, 898, 296, 922, 28327911, ⟨10924309808,3180⟩, ⟨16058599150,(-3210)⟩, ⟨23689645467,(-3206)⟩, 5485596, 2, 1, cc3_c15_fw, cc3_c15_sw, 5540540929, 2018018297, 3976411909, (⟨23559806879,3140⟩, ⟨17090283911,3144⟩), (⟨50502963791,1568⟩, ⟨36634849934,1572⟩), (⟨32902659457,(-7)⟩, ⟨23867589171,(-3)⟩), [⟨4, ⟨93184198956,(-11)⟩, ⟨51045961615,668⟩, ⟨61646596435,(-11)⟩, ⟨15468665960,1473⟩, 120⟩, ⟨2, ⟨93184198956,(-11)⟩, ⟨51045961615,668⟩, ⟨61646596435,(-11)⟩, ⟨15468665960,1473⟩, 121⟩, ⟨4, ⟨49639921374,(-11)⟩, ⟨13623223877,858⟩, ⟨48740103734,(-11)⟩, ⟨12343923318,1276⟩, 122⟩, ⟨2, ⟨49639921374,(-11)⟩, ⟨13623223877,858⟩, ⟨48740103734,(-11)⟩, ⟨12343923318,1276⟩, 123⟩, ⟨4, ⟨39407218324,(-11)⟩, ⟨90567109695,1003⟩, ⟨40121906386,(-11)⟩, ⟨14356000957,1181⟩, 124⟩, ⟨2, ⟨39407218324,(-11)⟩, ⟨90567109695,1003⟩, ⟨40121906386,(-11)⟩, ⟨14356000957,1181⟩, 125⟩, ⟨6, ⟨31272646435,(-11)⟩, ⟨12227666731,1108⟩, ⟨31272646435,(-11)⟩, ⟨12227666731,1108⟩, 126⟩, ⟨2, ⟨31272646435,(-11)⟩, ⟨12227666731,1108⟩, ⟨31272646435,(-11)⟩, ⟨12227666731,1108⟩, 127⟩], 1, 12493766⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c15_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c15 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c16_fw : WitRunTree := (wL [1573920,1508384,1442848,1377312,1311776,1246227,1205280,1139744,1074208,1008672,943136,877600,812064,746521])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c16_sw : WitRunTree := (wL [1273376,1142304,1011232,880160,749088,618016,486944,355872,224800,93719])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c16 : CoarseCellCertDP := ⟨14976, 15200, 8, 8, 168, 596, 959, 911, 300, 936, 30127067, ⟨48953398498,3228⟩, ⟨37600301432,(-3259)⟩, ⟨56310211424,(-3255)⟩, 5354984, 2, 1, cc3_c16_fw, cc3_c16_sw, 5600000390, 2006016654, 3859522210, (⟨34577838706,3185⟩, ⟨25442373720,3189⟩), (⟨19609197456,1591⟩, ⟨14428447489,1595⟩), (⟨33347316975,(-7)⟩, ⟨24536955831,(-3)⟩), [⟨4, ⟨93021403204,(-11)⟩, ⟨14471793522,683⟩, ⟨61126452114,(-11)⟩, ⟨10762373950,1494⟩, 128⟩, ⟨2, ⟨93021403204,(-11)⟩, ⟨14471793522,683⟩, ⟨61126452114,(-11)⟩, ⟨10762373950,1494⟩, 129⟩, ⟨4, ⟨49591592998,(-11)⟩, ⟨15867456447,876⟩, ⟨48001991480,(-11)⟩, ⟨15088873905,1293⟩, 130⟩, ⟨2, ⟨49591592998,(-11)⟩, ⟨15867456447,876⟩, ⟨48001991480,(-11)⟩, ⟨15088873905,1293⟩, 131⟩, ⟨4, ⟨39375872842,(-11)⟩, ⟨63498001007,1024⟩, ⟨39164200273,(-11)⟩, ⟨27146068713,1196⟩, 132⟩, ⟨2, ⟨39375872842,(-11)⟩, ⟨63498001007,1024⟩, ⟨39164200273,(-11)⟩, ⟨27146068713,1196⟩, 133⟩, ⟨6, ⟨29967314194,(-11)⟩, ⟨92523105388,1121⟩, ⟨29967314194,(-11)⟩, ⟨92523105388,1121⟩, 134⟩, ⟨2, ⟨29967314194,(-11)⟩, ⟨92523105388,1121⟩, ⟨29967314194,(-11)⟩, ⟨92523105388,1121⟩, 135⟩], 1, 25188848⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c16_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c17_fw : WitRunTree := (wL [1594400,1528864,1463328,1397792,1332256,1266710,1219616,1154080,1088544,1023008,957472,891936,826400,760854])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c17_sw : WitRunTree := (wL [1256992,1125920,994848,863776,732704,601632,470560,339488,208416,77318,50178,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c17 : CoarseCellCertDP := ⟨15200, 15360, 8, 8, 172, 600, 959, 925, 308, 950, 32006277, ⟨21924430680,3277⟩, ⟨87989069547,(-3308)⟩, ⟨13374338572,(-3303)⟩, 5230447, 2, 1, cc3_c17_fw, cc3_c17_sw, 5584415989, 2146031904, 3831663503, (⟨15127940834,3234⟩, ⟨11300571803,3238⟩), (⟨42109584061,1615⟩, ⟨31455859294,1619⟩), (⟨34236632650,(-7)⟩, ⟨25574764590,(-3)⟩), [⟨4, ⟨92289750721,(-11)⟩, ⟨12758647962,690⟩, ⟨61331133440,(-11)⟩, ⟨85267454941,1507⟩, 136⟩, ⟨2, ⟨92289750721,(-11)⟩, ⟨12758647962,690⟩, ⟨61331133440,(-11)⟩, ⟨85267454941,1507⟩, 137⟩, ⟨4, ⟨49372754603,(-11)⟩, ⟨14037776525,883⟩, ⟨48408069627,(-11)⟩, ⟨12015414550,1307⟩, 138⟩, ⟨2, ⟨49372754603,(-11)⟩, ⟨14037776525,883⟩, ⟨48408069627,(-11)⟩, ⟨12015414550,1307⟩, 139⟩, ⟨4, ⟨39233720650,(-11)⟩, ⟨56221323554,1031⟩, ⟨39767171273,(-11)⟩, ⟨21765357352,1210⟩, 140⟩, ⟨2, ⟨39233720650,(-11)⟩, ⟨56221323554,1031⟩, ⟨39767171273,(-11)⟩, ⟨21765357352,1210⟩, 141⟩, ⟨6, ⟨30872362349,(-11)⟩, ⟨75265450129,1135⟩, ⟨30872362349,(-11)⟩, ⟨75265450129,1135⟩, 142⟩, ⟨2, ⟨30872362349,(-11)⟩, ⟨75265450129,1135⟩, ⟨30872362349,(-11)⟩, ⟨75265450129,1135⟩, 143⟩], 1, 102534774⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c17_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c17 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p05_l0 : List CoarseCellCertDP := [cc3_c15]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p05_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14752 14976 cc3_p05_l0 = true := checkCoarseListDP_singleton rfl rfl cc3_c15_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p05_s1 : List CoarseCellCertDP := [cc3_c16]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p05_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14976 15200 cc3_p05_s1 = true := checkCoarseListDP_singleton rfl rfl cc3_c16_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p05_l1 : List CoarseCellCertDP := cc3_p05_l0 ++ cc3_p05_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p05_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14752 15200 cc3_p05_l1 = true := checkCoarseListDP_append cc3_p05_l0_ok cc3_p05_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p05_s2 : List CoarseCellCertDP := [cc3_c17]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p05_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 15200 15360 cc3_p05_s2 = true := checkCoarseListDP_singleton rfl rfl cc3_c17_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p05_l2 : List CoarseCellCertDP := cc3_p05_l1 ++ cc3_p05_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p05_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14752 15360 cc3_p05_l2 = true := checkCoarseListDP_append cc3_p05_l1_ok cc3_p05_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_p05_cells : List CoarseCellCertDP := cc3_p05_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_p05_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 14752 15360 cc3_p05_cells = true := cc3_p05_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

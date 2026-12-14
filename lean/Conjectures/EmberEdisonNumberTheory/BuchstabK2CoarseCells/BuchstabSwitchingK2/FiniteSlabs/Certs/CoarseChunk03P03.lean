import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P03 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc3_c9_fw : WitRunTree := (wL [1422368,1356832,1291296,1225760,1160200,1141792,1076256,1010720,945184,879648,814112,748576,683032])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c9_sw : WitRunTree := (wL [1338912,1207840,1076768,945696,814624,683552,552480,421408,290336,159258,50178,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c9 : CoarseCellCertDP := ⟨13536, 13728, 8, 8, 152, 536, 959, 824, 272, 846, 25690247, ⟨90060469974,2915⟩, ⟨16739868988,(-2946)⟩, ⟨22659086664,(-2942)⟩, 5918674, 2, 1, cc3_c9_fw, cc3_c9_sw, 5588235645, 2039674660, 3915723503, (⟨18613945563,2883⟩, ⟨12400610535,2887⟩), (⟨13044454800,1440⟩, ⟨86902157878,1443⟩), (⟨30234773013,(-7)⟩, ⟨20142405782,(-3)⟩), [⟨4, ⟨92760128930,(-11)⟩, ⟨12277400207,614⟩, ⟨61458983111,(-11)⟩, ⟨12921660889,1348⟩, 72⟩, ⟨2, ⟨92760128930,(-11)⟩, ⟨12277400207,614⟩, ⟨61458983111,(-11)⟩, ⟨12921660889,1348⟩, 73⟩, ⟨4, ⟨49513753100,(-11)⟩, ⟨18043268373,787⟩, ⟨48526805500,(-11)⟩, ⟨79087370636,1167⟩, 74⟩, ⟨2, ⟨49513753100,(-11)⟩, ⟨18043268373,787⟩, ⟨48526805500,(-11)⟩, ⟨79087370636,1167⟩, 75⟩, ⟨4, ⟨39325350260,(-11)⟩, ⟨37284369404,920⟩, ⟨39880176266,(-11)⟩, ⟨12386835127,1081⟩, 76⟩, ⟨2, ⟨39325350260,(-11)⟩, ⟨37284369404,920⟩, ⟨39880176266,(-11)⟩, ⟨12386835127,1081⟩, 77⟩, ⟨6, ⟨30982008150,(-11)⟩, ⟨18866026118,1014⟩, ⟨30982008150,(-11)⟩, ⟨18866026118,1014⟩, 78⟩, ⟨2, ⟨30982008150,(-11)⟩, ⟨18866026118,1014⟩, ⟨30982008150,(-11)⟩, ⟨18866026118,1014⟩, 79⟩], 1, 27962439⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c9_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c9 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c10_fw : WitRunTree := (wL [1438752,1373216,1307680,1242144,1176585,1156128,1090592,1025056,959520,893984,828448,762912,697371])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c10_sw : WitRunTree := (wL [1322528,1191456,1060384,929312,798240,667168,536096,405024,273952,142880,11779])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c10 : CoarseCellCertDP := ⟨13728, 13920, 8, 8, 156, 544, 959, 835, 276, 858, 27752466, ⟨45500504549,2957⟩, ⟨34894980721,(-2988)⟩, ⟨47903829534,(-2984)⟩, 5766911, 2, 1, cc3_c10_fw, cc3_c10_sw, 5652174273, 2055703325, 3854676385, (⟨30743467340,2921⟩, ⟨20751840455,2925⟩), (⟨17010754340,1459⟩, ⟨11482259180,1463⟩), (⟨30679420307,(-7)⟩, ⟨20708608708,(-3)⟩), [⟨4, ⟨92274860672,(-11)⟩, ⟨61354228777,624⟩, ⟨61287211146,(-11)⟩, ⟨30330677037,1365⟩, 80⟩, ⟨2, ⟨92274860672,(-11)⟩, ⟨61354228777,624⟩, ⟨61287211146,(-11)⟩, ⟨30330677037,1365⟩, 81⟩, ⟨4, ⟨49368273102,(-11)⟩, ⟨57905308106,799⟩, ⟨48346087888,(-11)⟩, ⟨24666860957,1183⟩, 82⟩, ⟨2, ⟨49368273102,(-11)⟩, ⟨57905308106,799⟩, ⟨48346087888,(-11)⟩, ⟨24666860957,1183⟩, 83⟩, ⟨4, ⟨39230805893,(-11)⟩, ⟨29370061324,934⟩, ⟨39687086931,(-11)⟩, ⟨48211106840,1095⟩, 84⟩, ⟨2, ⟨39230805893,(-11)⟩, ⟨29370061324,934⟩, ⟨39687086931,(-11)⟩, ⟨48211106840,1095⟩, 85⟩, ⟨6, ⟨30763876999,(-11)⟩, ⟨14792288030,1028⟩, ⟨30763876999,(-11)⟩, ⟨14792288030,1028⟩, 86⟩, ⟨2, ⟨30763876999,(-11)⟩, ⟨14792288030,1028⟩, ⟨30763876999,(-11)⟩, ⟨14792288030,1028⟩, 87⟩], 1, 37870585⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c10_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c11_fw : WitRunTree := (wL [1463328,1397792,1332256,1266720,1201172,1158176,1092640,1027104,961568,896032,830496,764960,699416])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c11_sw : WitRunTree := (wL [1322528,1191456,1060384,929312,798240,667168,536096,405024,273952,142880,11779])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c11 : CoarseCellCertDP := ⟨13920, 14112, 8, 8, 156, 552, 959, 847, 280, 870, 26623720, ⟨22402165146,2999⟩, ⟨70874939305,(-3030)⟩, ⟨98657915514,(-3026)⟩, 5766911, 2, 1, cc3_c11_fw, cc3_c11_sw, 5571428938, 2056435809, 3890026774, (⟨15136417902,2963⟩, ⟨10362391696,2967⟩), (⟨12108988259,1480⟩, ⟨82898133622,1483⟩), (⟨31124064256,(-7)⟩, ⟨21307534390,(-3)⟩), [⟨4, ⟨92909336108,(-11)⟩, ⟨19743725638,632⟩, ⟨61323021909,(-11)⟩, ⟨21294670515,1386⟩, 88⟩, ⟨2, ⟨92909336108,(-11)⟩, ⟨19743725638,632⟩, ⟨61323021909,(-11)⟩, ⟨21294670515,1386⟩, 89⟩, ⟨4, ⟨49558247296,(-11)⟩, ⟨76264972167,810⟩, ⟨48306544712,(-11)⟩, ⟨30590694051,1200⟩, 90⟩, ⟨2, ⟨49558247296,(-11)⟩, ⟨76264972167,810⟩, ⟨48306544712,(-11)⟩, ⟨30590694051,1200⟩, 91⟩, ⟨4, ⟨39354235020,(-11)⟩, ⟨23264435520,948⟩, ⟨39576782159,(-11)⟩, ⟨93133113768,1110⟩, 92⟩, ⟨2, ⟨39354235020,(-11)⟩, ⟨23264435520,948⟩, ⟨39576782159,(-11)⟩, ⟨93133113768,1110⟩, 93⟩, ⟨6, ⟨30550293649,(-11)⟩, ⟨11599335183,1042⟩, ⟨30550293649,(-11)⟩, ⟨11599335183,1042⟩, 94⟩, ⟨2, ⟨30550293649,(-11)⟩, ⟨11599335183,1042⟩, ⟨30550293649,(-11)⟩, ⟨11599335183,1042⟩, 95⟩], 1, 36231773⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c11_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p03_l0 : List CoarseCellCertDP := [cc3_c9]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p03_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 13536 13728 cc3_p03_l0 = true := checkCoarseListDP_singleton rfl rfl cc3_c9_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p03_s1 : List CoarseCellCertDP := [cc3_c10]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p03_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 13728 13920 cc3_p03_s1 = true := checkCoarseListDP_singleton rfl rfl cc3_c10_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p03_l1 : List CoarseCellCertDP := cc3_p03_l0 ++ cc3_p03_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p03_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 13536 13920 cc3_p03_l1 = true := checkCoarseListDP_append cc3_p03_l0_ok cc3_p03_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p03_s2 : List CoarseCellCertDP := [cc3_c11]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p03_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 13920 14112 cc3_p03_s2 = true := checkCoarseListDP_singleton rfl rfl cc3_c11_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p03_l2 : List CoarseCellCertDP := cc3_p03_l1 ++ cc3_p03_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p03_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 13536 14112 cc3_p03_l2 = true := checkCoarseListDP_append cc3_p03_l1_ok cc3_p03_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_p03_cells : List CoarseCellCertDP := cc3_p03_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_p03_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 13536 14112 cc3_p03_cells = true := cc3_p03_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P08 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc7_c24_fw : WitRunTree := (wL [1395744,1330208,1264672,1199136,1133600,1068064,1002528,936992,871456,805920,740384,674844])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c24_sw : WitRunTree := (wL [1338912,1207840,1076768,945696,814624,683552,552480,421408,290336,159264,28167])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c24 : CoarseCellCertDP := ⟨53760, 54400, 32, 32, 152, 532, 959, 818, 272, 833, 14447545, ⟨68585253113,11640⟩, ⟨19761951475,(-11680)⟩, ⟨10624025114,(-11675)⟩, 1477497, 2, 1, cc7_c24_fw, cc7_c24_sw, 5588235645, 2085791238, 3836684841, (⟨86135359848,11497⟩, ⟨22824147653,11502⟩), (⟨11241226215,5748⟩, ⟨29787001225,5752⟩), (⟨12112197710,(-6)⟩, ⟨32094901492,(-2)⟩), [⟨4, ⟨92434589273,(-11)⟩, ⟨78549331166,2471⟩, ⟨61231397625,(-11)⟩, ⟨86982450406,5367⟩, 192⟩, ⟨2, ⟨92434589273,(-11)⟩, ⟨78549331166,2471⟩, ⟨61231397625,(-11)⟩, ⟨86982450406,5367⟩, 193⟩, ⟨4, ⟨49416288975,(-11)⟩, ⟨14318419965,3158⟩, ⟨48241229214,(-11)⟩, ⟨79077756336,4654⟩, 194⟩, ⟨2, ⟨49416288975,(-11)⟩, ⟨14318419965,3158⟩, ⟨48241229214,(-11)⟩, ⟨79077756336,4654⟩, 195⟩, ⟨4, ⟨39262027584,(-11)⟩, ⟨14390891091,3686⟩, ⟨39534368568,(-11)⟩, ⟨35095568657,4311⟩, 196⟩, ⟨2, ⟨39262027584,(-11)⟩, ⟨14390891091,3686⟩, ⟨39534368568,(-11)⟩, ⟨35095568657,4311⟩, 197⟩, ⟨6, ⟨30538094473,(-11)⟩, ⟨24103183888,4047⟩, ⟨30538094473,(-11)⟩, ⟨24103183888,4047⟩, 198⟩, ⟨2, ⟨30538094473,(-11)⟩, ⟨24103183888,4047⟩, ⟨30538094473,(-11)⟩, ⟨24103183888,4047⟩, 199⟩], 1, 41823595⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_c24_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc7_envTab cc7_c24 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c25_fw : WitRunTree := (wL [1416224,1350688,1285152,1219616,1154080,1088544,1023008,957472,891936,826400,760864,695328,629764])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c25_sw : WitRunTree := (wL [1338912,1207840,1076768,945696,814624,683552,552480,421408,290336,159264,28167])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c25 : CoarseCellCertDP := ⟨54400, 55040, 32, 32, 152, 540, 959, 827, 272, 843, 13418851, ⟨64634583538,11779⟩, ⟨20969864274,(-11819)⟩, ⟨11407606166,(-11814)⟩, 1477497, 2, 1, cc7_c25_fw, cc7_c25_sw, 5588235645, 1947090659, 3831395677, (⟨10279979783,11623⟩, ⟨27535953847,11627⟩), (⟨38834621937,5810⟩, ⟨10402241833,5815⟩), (⟨12112197710,(-6)⟩, ⟨32443732787,(-2)⟩), [⟨4, ⟨93082589420,(-11)⟩, ⟨82529843394,2501⟩, ⟨61060617570,(-11)⟩, ⟨26627829206,5437⟩, 200⟩, ⟨2, ⟨93082589420,(-11)⟩, ⟨82529843394,2501⟩, ⟨61060617570,(-11)⟩, ⟨26627829206,5437⟩, 201⟩, ⟨4, ⟨49609772566,(-11)⟩, ⟨42593874920,3202⟩, ⟨47896284898,(-11)⟩, ⟨23595957848,4709⟩, 202⟩, ⟨2, ⟨49609772566,(-11)⟩, ⟨42593874920,3202⟩, ⟨47896284898,(-11)⟩, ⟨23595957848,4709⟩, 203⟩, ⟨4, ⟨39387666014,(-11)⟩, ⟨56126620463,3741⟩, ⟨39018473510,(-11)⟩, ⟨61771391247,4358⟩, 204⟩, ⟨2, ⟨39387666014,(-11)⟩, ⟨56126620463,3741⟩, ⟨39018473510,(-11)⟩, ⟨61771391247,4358⟩, 205⟩, ⟨6, ⟨29757927516,(-11)⟩, ⟨11563929201,4089⟩, ⟨29757927516,(-11)⟩, ⟨11563929201,4089⟩, 206⟩, ⟨2, ⟨29757927516,(-11)⟩, ⟨11563929201,4089⟩, ⟨29757927516,(-11)⟩, ⟨11563929201,4089⟩, 207⟩], 1, 40859015⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_c25_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc7_envTab cc7_c25 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c26_fw : WitRunTree := (wL [1428512,1362976,1297440,1231904,1166368,1100832,1035296,969760,904224,838688,773152,707616,642052])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c26_sw : WitRunTree := (wL [1322528,1191456,1060384,929312,798240,667168,536096,405024,273952,142880,11779])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c26 : CoarseCellCertDP := ⟨55040, 55808, 32, 32, 156, 544, 959, 837, 276, 853, 15067524, ⟨62503938726,11918⟩, ⟨22837200343,(-11958)⟩, ⟨12569595070,(-11953)⟩, 1439611, 2, 1, cc7_c26_fw, cc7_c26_sw, 5652174273, 1977174969, 3895684688, (⟨96878291145,11761⟩, ⟨26259829598,11766⟩), (⟨12097001683,5880⟩, ⟨32790132762,5884⟩), (⟨12290357232,(-6)⟩, ⟨33314242314,(-2)⟩), [⟨4, ⟨92274860672,(-11)⟩, ⟨51012053292,2529⟩, ⟨61492620298,(-11)⟩, ⟨82321765169,5506⟩, 208⟩, ⟨2, ⟨92274860672,(-11)⟩, ⟨51012053292,2529⟩, ⟨61492620298,(-11)⟩, ⟨82321765169,5506⟩, 209⟩, ⟨4, ⟨49368273102,(-11)⟩, ⟨26428632558,3230⟩, ⟨48645690272,(-11)⟩, ⟨73569407443,4778⟩, 210⟩, ⟨2, ⟨49368273102,(-11)⟩, ⟨26428632558,3230⟩, ⟨48645690272,(-11)⟩, ⟨73569407443,4778⟩, 211⟩, ⟨4, ⟨39230805893,(-11)⟩, ⟨34856415007,3769⟩, ⟨40080194000,(-11)⟩, ⟨19478882037,4428⟩, 212⟩, ⟨2, ⟨39230805893,(-11)⟩, ⟨34856415007,3769⟩, ⟨40080194000,(-11)⟩, ⟨19478882037,4428⟩, 213⟩, ⟨6, ⟨31301826720,(-11)⟩, ⟨37341308304,4158⟩, ⟨31301826720,(-11)⟩, ⟨37341308304,4158⟩, 214⟩, ⟨2, ⟨31301826720,(-11)⟩, ⟨37341308304,4158⟩, ⟨31301826720,(-11)⟩, ⟨37341308304,4158⟩, 215⟩], 1, 12255793⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_c26_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc7_envTab cc7_c26 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p08_l0 : List CoarseCellCertDP := [cc7_c24]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p08_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 53760 54400 cc7_p08_l0 = true := checkCoarseListDP_singleton rfl rfl cc7_c24_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p08_s1 : List CoarseCellCertDP := [cc7_c25]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p08_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 54400 55040 cc7_p08_s1 = true := checkCoarseListDP_singleton rfl rfl cc7_c25_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p08_l1 : List CoarseCellCertDP := cc7_p08_l0 ++ cc7_p08_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p08_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 53760 55040 cc7_p08_l1 = true := checkCoarseListDP_append cc7_p08_l0_ok cc7_p08_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p08_s2 : List CoarseCellCertDP := [cc7_c26]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p08_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 55040 55808 cc7_p08_s2 = true := checkCoarseListDP_singleton rfl rfl cc7_c26_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p08_l2 : List CoarseCellCertDP := cc7_p08_l1 ++ cc7_p08_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p08_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 53760 55808 cc7_p08_l2 = true := checkCoarseListDP_append cc7_p08_l1_ok cc7_p08_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_p08_cells : List CoarseCellCertDP := cc7_p08_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_p08_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 53760 55808 cc7_p08_cells = true := cc7_p08_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

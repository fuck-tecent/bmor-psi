import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P09 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc7_c27_fw : WitRunTree := (wL [1453088,1387552,1322016,1256480,1190944,1125408,1059872,994336,928800,863264,797728,732192,666636])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c27_sw : WitRunTree := (wL [1322528,1191456,1060384,929312,798240,667168,536096,405024,273952,142880,11779])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c27 : CoarseCellCertDP := ⟨55808, 56576, 32, 32, 156, 552, 959, 849, 280, 865, 13848613, ⟨36727252140,12085⟩, ⟨38865280903,(-12125)⟩, ⟨21689935967,(-12120)⟩, 1439611, 2, 1, cc7_c27_fw, cc7_c27_sw, 5571428938, 1977312398, 3930728396, (⟨56925587371,11928⟩, ⟨15648843969,11933⟩), (⟨29748739025,5963⟩, ⟨81779283580,5967⟩), (⟨12468516995,(-6)⟩, ⟨34275953220,(-2)⟩), [⟨4, ⟨92909336108,(-11)⟩, ⟨53589950087,2559⟩, ⟨61525256327,(-11)⟩, ⟨19965750141,5590⟩, 216⟩, ⟨2, ⟨92909336108,(-11)⟩, ⟨53589950087,2559⟩, ⟨61525256327,(-11)⟩, ⟨19965750141,5590⟩, 217⟩, ⟨4, ⟨49558247296,(-11)⟩, ⟨78613592349,3274⟩, ⟨48602177123,(-11)⟩, ⟨17443428219,4847⟩, 218⟩, ⟨2, ⟨49558247296,(-11)⟩, ⟨78613592349,3274⟩, ⟨48602177123,(-11)⟩, ⟨17443428219,4847⟩, 219⟩, ⟨4, ⟨39354235020,(-11)⟩, ⟨13593792818,3825⟩, ⟨39965635339,(-11)⟩, ⟨27351678686,4489⟩, 220⟩, ⟨2, ⟨39354235020,(-11)⟩, ⟨13593792818,3825⟩, ⟨39965635339,(-11)⟩, ⟨27351678686,4489⟩, 221⟩, ⟨6, ⟨31084861670,(-11)⟩, ⟨14416587416,4214⟩, ⟨31084861670,(-11)⟩, ⟨14416587416,4214⟩, 222⟩, ⟨2, ⟨31084861670,(-11)⟩, ⟨14416587416,4214⟩, ⟨31084861670,(-11)⟩, ⟨14416587416,4214⟩, 223⟩], 1, 13089821⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_c27_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc7_envTab cc7_c27 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c28_fw : WitRunTree := (wL [1469472,1403936,1338400,1272864,1207328,1141792,1076256,1010720,945184,879648,814112,748576,683024])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c28_sw : WitRunTree := (wL [1306144,1175072,1044000,912928,781856,650784,519712,388640,257568,126482,50178,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c28 : CoarseCellCertDP := ⟨56576, 57344, 32, 32, 160, 560, 959, 861, 284, 877, 15259062, ⟨22130728541,12252⟩, ⟨67838568985,(-12292)⟩, ⟨38380348790,(-12287)⟩, 1403619, 2, 1, cc7_c28_fw, cc7_c28_sw, 5633803186, 1977470836, 3871040737, (⟨33449418432,12095⟩, ⟨93236908938,12099⟩), (⟨73142611672,6046⟩, ⟨20387771578,6051⟩), (⟨12646669753,(-6)⟩, ⟨35251327270,(-2)⟩), [⟨4, ⟨92434589273,(-11)⟩, ⟨33956478743,2602⟩, ⟨61357769794,(-11)⟩, ⟨61124999749,5659⟩, 224⟩, ⟨2, ⟨92434589273,(-11)⟩, ⟨33956478743,2602⟩, ⟨61357769794,(-11)⟩, ⟨61124999749,5659⟩, 225⟩, ⟨4, ⟨49416288975,(-11)⟩, ⟨84134893077,3324⟩, ⟨48425957203,(-11)⟩, ⟨16694091508,4909⟩, 226⟩, ⟨2, ⟨49416288975,(-11)⟩, ⟨84134893077,3324⟩, ⟨48425957203,(-11)⟩, ⟨16694091508,4909⟩, 227⟩, ⟨4, ⟨39262027584,(-11)⟩, ⟨52724877472,3880⟩, ⟨39777384316,(-11)⟩, ⟨63695955039,4547⟩, 228⟩, ⟨2, ⟨39262027584,(-11)⟩, ⟨52724877472,3880⟩, ⟨39777384316,(-11)⟩, ⟨63695955039,4547⟩, 229⟩, ⟨6, ⟨30872351126,(-11)⟩, ⟨55664321437,4269⟩, ⟨30872351126,(-11)⟩, ⟨55664321437,4269⟩, 230⟩, ⟨2, ⟨30872351126,(-11)⟩, ⟨55664321437,4269⟩, ⟨30872351126,(-11)⟩, ⟨55664321437,4269⟩, 231⟩], 1, 26657327⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_c28_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc7_envTab cc7_c28 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c29_fw : WitRunTree := (wL [1494048,1428512,1362976,1297440,1231904,1166368,1100832,1035296,969760,904224,838688,773152,707604])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c29_sw : WitRunTree := (wL [1306144,1175072,1044000,912928,781856,650784,519712,388640,257568,126482,50178,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c29 : CoarseCellCertDP := ⟨57344, 57600, 32, 32, 160, 564, 959, 872, 288, 889, 14115394, ⟨13003994048,12419⟩, ⟨11545044929,(-12458)⟩, ⟨66203905634,(-12454)⟩, 1403619, 2, 1, cc7_c29_fw, cc7_c29_sw, 5555555931, 1991952573, 3779131747, (⟨24891221029,12248⟩, ⟨70257960477,12252⟩), (⟨20233657804,6123⟩, ⟨57111522518,6127⟩), (⟨12824820645,(-6)⟩, ⟨36199338753,(-2)⟩), [⟨4, ⟨92743925543,(-11)⟩, ⟨34800934086,2617⟩, ⟨61175984578,(-11)⟩, ⟨37999432803,5687⟩, 232⟩, ⟨2, ⟨92743925543,(-11)⟩, ⟨34800934086,2617⟩, ⟨61175984578,(-11)⟩, ⟨37999432803,5687⟩, 233⟩, ⟨4, ⟨49508914481,(-11)⟩, ⟨14509982773,3347⟩, ⟨48115036891,(-11)⟩, ⟨32359633446,4929⟩, 234⟩, ⟨2, ⟨49508914481,(-11)⟩, ⟨14509982773,3347⟩, ⟨48115036891,(-11)⟩, ⟨32359633446,4929⟩, 235⟩, ⟨4, ⟨39322208229,(-11)⟩, ⟨32925137385,3908⟩, ⟨39339347059,(-11)⟩, ⟨29937179739,4564⟩, 236⟩, ⟨2, ⟨39322208229,(-11)⟩, ⟨32925137385,3908⟩, ⟨39339347059,(-11)⟩, ⟨29937179739,4564⟩, 237⟩, ⟨6, ⟨30238093955,(-11)⟩, ⟨43051178775,4283⟩, ⟨30238093955,(-11)⟩, ⟨43051178775,4283⟩, 238⟩, ⟨2, ⟨30238093955,(-11)⟩, ⟨43051178775,4283⟩, ⟨30238093955,(-11)⟩, ⟨43051178775,4283⟩, 239⟩], 1, 172619203⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_c29_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc7_envTab cc7_c29 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p09_l0 : List CoarseCellCertDP := [cc7_c27]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p09_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 55808 56576 cc7_p09_l0 = true := checkCoarseListDP_singleton rfl rfl cc7_c27_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p09_s1 : List CoarseCellCertDP := [cc7_c28]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p09_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 56576 57344 cc7_p09_s1 = true := checkCoarseListDP_singleton rfl rfl cc7_c28_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p09_l1 : List CoarseCellCertDP := cc7_p09_l0 ++ cc7_p09_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p09_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 55808 57344 cc7_p09_l1 = true := checkCoarseListDP_append cc7_p09_l0_ok cc7_p09_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p09_s2 : List CoarseCellCertDP := [cc7_c29]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p09_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 57344 57600 cc7_p09_s2 = true := checkCoarseListDP_singleton rfl rfl cc7_c29_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p09_l2 : List CoarseCellCertDP := cc7_p09_l1 ++ cc7_p09_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p09_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 55808 57600 cc7_p09_l2 = true := checkCoarseListDP_append cc7_p09_l1_ok cc7_p09_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_p09_cells : List CoarseCellCertDP := cc7_p09_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_p09_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 55808 57600 cc7_p09_cells = true := cc7_p09_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

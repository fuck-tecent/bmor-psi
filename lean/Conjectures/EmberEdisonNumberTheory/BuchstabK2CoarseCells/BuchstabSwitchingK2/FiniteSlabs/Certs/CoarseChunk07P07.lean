import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P07 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc7_c21_fw : WitRunTree := (wL [1350688,1285152,1219616,1154080,1088544,1023008,957472,891936,826400,760864,695328,629776])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c21_sw : WitRunTree := (wL [1350667,1326624,1195552,1064480,933408,802336,671264,540192,409120,278048,146976,15876])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c21 : CoarseCellCertDP := ⟨51840, 52480, 32, 32, 144, 512, 959, 788, 260, 803, 12211096, ⟨77661306022,11223⟩, ⟨15669315095,(-11263)⟩, ⟨81229729454,(-11259)⟩, 1559585, 2, 1, cc7_c21_fw, cc7_c21_sw, 5538461881, 1992721966, 3943756635, (⟨10291503955,11081⟩, ⟨26282442801,11085⟩), (⟨37141841272,5539⟩, ⟨94852834241,5543⟩), (⟨11577745721,(-6)⟩, ⟨29567247023,(-2)⟩), [⟨4, ⟨93118230702,(-11)⟩, ⟨19098406104,2371⟩, ⟨61569340983,(-11)⟩, ⟨18850266695,5187⟩, 168⟩, ⟨2, ⟨93118230702,(-11)⟩, ⟨19098406104,2371⟩, ⟨61569340983,(-11)⟩, ⟨18850266695,5187⟩, 169⟩, ⟨4, ⟨49620353637,(-11)⟩, ⟨72503457835,3035⟩, ⟨48636741616,(-11)⟩, ⟨56094711067,4496⟩, 170⟩, ⟨2, ⟨49620353637,(-11)⟩, ⟨72503457835,3035⟩, ⟨48636741616,(-11)⟩, ⟨56094711067,4496⟩, 171⟩, ⟨4, ⟨39394528872,(-11)⟩, ⟨15322042571,3547⟩, ⟨39992187062,(-11)⟩, ⟨17280820955,4164⟩, 172⟩, ⟨2, ⟨39394528872,(-11)⟩, ⟨15322042571,3547⟩, ⟨39992187062,(-11)⟩, ⟨17280820955,4164⟩, 173⟩, ⟨6, ⟨31101391513,(-11)⟩, ⟨26048222390,3908⟩, ⟨31101391513,(-11)⟩, ⟨26048222390,3908⟩, 174⟩, ⟨2, ⟨31101391513,(-11)⟩, ⟨26048222390,3908⟩, ⟨31101391513,(-11)⟩, ⟨26048222390,3908⟩, 175⟩], 1, 14258018⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_c21_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc7_envTab cc7_c21 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c22_fw : WitRunTree := (wL [1362976,1297440,1231904,1166368,1100832,1035296,969760,904224,838688,773152,707616,642068])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c22_sw : WitRunTree := (wL [1355296,1224224,1093152,962080,831008,699936,568864,437792,306720,175648,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c22 : CoarseCellCertDP := ⟨52480, 53120, 32, 32, 148, 520, 959, 798, 264, 813, 13834466, ⟨75206809514,11362⟩, ⟨17088959324,(-11402)⟩, ⟨89682858534,(-11398)⟩, 1517432, 2, 1, cc7_c22_fw, cc7_c22_sw, 5606060956, 2024183204, 3836878899, (⟨96986894675,11219⟩, ⟨25078871226,11224⟩), (⟨11577446120,5609⟩, ⟨29936960178,5613⟩), (⟨11755909696,(-6)⟩, ⟨30398431292,(-2)⟩), [⟨4, ⟨92602146358,(-11)⟩, ⟨12096162087,2414⟩, ⟨61172917717,(-11)⟩, ⟨72812488270,5242⟩, 176⟩, ⟨2, ⟨92602146358,(-11)⟩, ⟨12096162087,2414⟩, ⟨61172917717,(-11)⟩, ⟨72812488270,5242⟩, 177⟩, ⟨4, ⟨49466520628,(-11)⟩, ⟨77577279158,3085⟩, ⟨48131179676,(-11)⟩, ⟨67525683046,4544⟩, 178⟩, ⟨2, ⟨49466520628,(-11)⟩, ⟨77577279158,3085⟩, ⟨48131179676,(-11)⟩, ⟨67525683046,4544⟩, 179⟩, ⟨4, ⟨39294671929,(-11)⟩, ⟨59416642126,3602⟩, ⟨39373778267,(-11)⟩, ⟨50414011198,4208⟩, 180⟩, ⟨2, ⟨39294671929,(-11)⟩, ⟨59416642126,3602⟩, ⟨39373778267,(-11)⟩, ⟨50414011198,4208⟩, 181⟩, ⟨6, ⟨30299765330,(-11)⟩, ⟨12494181150,3950⟩, ⟨30299765330,(-11)⟩, ⟨12494181150,3950⟩, 182⟩, ⟨2, ⟨30299765330,(-11)⟩, ⟨12494181150,3950⟩, ⟨30299765330,(-11)⟩, ⟨12494181150,3950⟩, 183⟩], 1, 29336860⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_c22_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc7_envTab cc7_c22 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c23_fw : WitRunTree := (wL [1383456,1317920,1252384,1186848,1121312,1055776,990240,924704,859168,793632,728096,662552])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c23_sw : WitRunTree := (wL [1355296,1224224,1093152,962080,831008,699936,568864,437792,306720,175648,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_c23 : CoarseCellCertDP := ⟨53120, 53760, 32, 32, 148, 524, 959, 808, 268, 823, 12811004, ⟨70874722945,11501⟩, ⟨18133490412,(-11541)⟩, ⟨96325101073,(-11537)⟩, 1517432, 2, 1, cc7_c23_fw, cc7_c23_sw, 5522388416, 2055203722, 3941724499, (⟨91400224690,11358⟩, ⟨23926750820,11363⟩), (⟨36079559582,5678⟩, ⟨94449071074,5682⟩), (⟨11934042932,(-6)⟩, ⟨31240937588,(-2)⟩), [⟨4, ⟨92934810734,(-11)⟩, ⟨12400016358,2429⟩, ⟨61619031711,(-11)⟩, ⟨22515347362,5312⟩, 184⟩, ⟨2, ⟨92934810734,(-11)⟩, ⟨12400016358,2429⟩, ⟨61619031711,(-11)⟩, ⟨22515347362,5312⟩, 185⟩, ⟨4, ⟨49565832819,(-11)⟩, ⟨13380830235,3108⟩, ⟨48735317820,(-11)⟩, ⟨65674192191,4606⟩, 186⟩, ⟨2, ⟨49565832819,(-11)⟩, ⟨13380830235,3108⟩, ⟨48735317820,(-11)⟩, ⟨65674192191,4606⟩, 187⟩, ⟨4, ⟨39359157931,(-11)⟩, ⟨37107959796,3630⟩, ⟨40137980032,(-11)⟩, ⟨12024805008,4267⟩, 188⟩, ⟨2, ⟨39359157931,(-11)⟩, ⟨37107959796,3630⟩, ⟨40137980032,(-11)⟩, ⟨12024805008,4267⟩, 189⟩, ⟨6, ⟨31318079859,(-11)⟩, ⟨50206199129,4005⟩, ⟨31318079859,(-11)⟩, ⟨50206199129,4005⟩, 190⟩, ⟨2, ⟨31318079859,(-11)⟩, ⟨50206199129,4005⟩, ⟨31318079859,(-11)⟩, ⟨50206199129,4005⟩, 191⟩], 1, 26983733⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_c23_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc7_envTab cc7_c23 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p07_l0 : List CoarseCellCertDP := [cc7_c21]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p07_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 51840 52480 cc7_p07_l0 = true := checkCoarseListDP_singleton rfl rfl cc7_c21_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p07_s1 : List CoarseCellCertDP := [cc7_c22]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p07_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 52480 53120 cc7_p07_s1 = true := checkCoarseListDP_singleton rfl rfl cc7_c22_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p07_l1 : List CoarseCellCertDP := cc7_p07_l0 ++ cc7_p07_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p07_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 51840 53120 cc7_p07_l1 = true := checkCoarseListDP_append cc7_p07_l0_ok cc7_p07_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p07_s2 : List CoarseCellCertDP := [cc7_c23]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p07_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 53120 53760 cc7_p07_s2 = true := checkCoarseListDP_singleton rfl rfl cc7_c23_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc7_p07_l2 : List CoarseCellCertDP := cc7_p07_l1 ++ cc7_p07_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc7_p07_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 51840 53760 cc7_p07_l2 = true := checkCoarseListDP_append cc7_p07_l1_ok cc7_p07_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc7_p07_cells : List CoarseCellCertDP := cc7_p07_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc7_p07_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 51840 53760 cc7_p07_cells = true := cc7_p07_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

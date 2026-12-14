import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P03 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc5_c9_fw : WitRunTree := (wL [1369120,1303584,1238048,1172512,1106976,1041440,975904,910368,844832,779296,713760,648212])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c9_sw : WitRunTree := (wL [1355296,1224224,1093152,962080,831008,699936,568864,437792,306720,175648,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c9 : CoarseCellCertDP := ⟨26256, 26624, 16, 16, 148, 520, 959, 799, 264, 816, 13609013, ⟨23804022854,5674⟩, ⟨25424387960,(-5708)⟩, ⟨66754273026,(-5704)⟩, 3004838, 2, 1, cc5_c9_fw, cc5_c9_sw, 5606060956, 2011902050, 3894004709, (⟨79800730013,5608⟩, ⟨10324618450,5613⟩), (⟨16770104486,2803⟩, ⟨21697161184,2807⟩), (⟨59365254823,(-7)⟩, ⟨76806766690,(-3)⟩), [⟨4, ⟨92602146358,(-11)⟩, ⟨88997299019,1201⟩, ⟨61388485590,(-11)⟩, ⟨15827734509,2623⟩, 72⟩, ⟨2, ⟨92602146358,(-11)⟩, ⟨88997299019,1201⟩, ⟨61388485590,(-11)⟩, ⟨15827734509,2623⟩, 73⟩, ⟨4, ⟨49466520628,(-11)⟩, ⟨52091331073,1537⟩, ⟨48446594494,(-11)⟩, ⟨13561039857,2274⟩, 74⟩, ⟨2, ⟨49466520628,(-11)⟩, ⟨52091331073,1537⟩, ⟨48446594494,(-11)⟩, ⟨13561039857,2274⟩, 75⟩, ⟨4, ⟨39294671929,(-11)⟩, ⟨12848824196,1796⟩, ⟨39789177160,(-11)⟩, ⟨10640095783,2106⟩, 76⟩, ⟨2, ⟨39294671929,(-11)⟩, ⟨12848824196,1796⟩, ⟨39789177160,(-11)⟩, ⟨10640095783,2106⟩, 77⟩, ⟨6, ⟨30872355855,(-11)⟩, ⟨46850317308,1976⟩, ⟨30872355855,(-11)⟩, ⟨46850317308,1976⟩, 78⟩, ⟨2, ⟨30872355855,(-11)⟩, ⟨46850317308,1976⟩, ⟨30872355855,(-11)⟩, ⟨46850317308,1976⟩, 79⟩], 1, 23663741⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c9_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c9 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c10_fw : WitRunTree := (wL [1391623,1379360,1313824,1248288,1182752,1117216,1051680,986144,920608,855072,789536,724000,658453])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c10_sw : WitRunTree := (wL [1355296,1224224,1093152,962080,831008,699936,568864,437792,306720,175648,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c10 : CoarseCellCertDP := ⟨26624, 27008, 16, 16, 148, 528, 959, 810, 268, 828, 12462358, ⟨57702039696,5757⟩, ⟨31265533002,(-5788)⟩, ⟨83241355065,(-5784)⟩, 3004838, 2, 1, cc5_c10_fw, cc5_c10_sw, 5522388416, 2027126673, 3935550569, (⟨21768859645,5685⟩, ⟨28547682539,5689⟩), (⟨28117804715,2841⟩, ⟨36873689104,2845⟩), (⟨60264779335,(-7)⟩, ⟨79031231620,(-3)⟩), [⟨4, ⟨93264258755,(-11)⟩, ⟨91556316312,1216⟩, ⟨61424284514,(-11)⟩, ⟨77972634149,2664⟩, 80⟩, ⟨2, ⟨93264258755,(-11)⟩, ⟨91556316312,1216⟩, ⟨61424284514,(-11)⟩, ⟨77972634149,2664⟩, 81⟩, ⟨4, ⟨49663639849,(-11)⟩, ⟨90026446923,1559⟩, ⟨48403856303,(-11)⟩, ⟨20872348460,2308⟩, 82⟩, ⟨2, ⟨49663639849,(-11)⟩, ⟨90026446923,1559⟩, ⟨48403856303,(-11)⟩, ⟨20872348460,2308⟩, 83⟩, ⟨4, ⟨39422595704,(-11)⟩, ⟨80375146526,1823⟩, ⟨39672689020,(-11)⟩, ⟨39811060212,2136⟩, 84⟩, ⟨2, ⟨39422595704,(-11)⟩, ⟨80375146526,1823⟩, ⟨39672689020,(-11)⟩, ⟨39811060212,2136⟩, 85⟩, ⟨6, ⟨30648307442,(-11)⟩, ⟨28999873429,2004⟩, ⟨30648307442,(-11)⟩, ⟨28999873429,2004⟩, 86⟩, ⟨2, ⟨30648307442,(-11)⟩, ⟨28999873429,2004⟩, ⟨30648307442,(-11)⟩, ⟨28999873429,2004⟩, 87⟩], 1, 15660096⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c10_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c11_fw : WitRunTree := (wL [1408004,1401888,1336352,1270816,1205280,1139744,1074208,1008672,943136,877600,812064,746528,680988])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c11_sw : WitRunTree := (wL [1338912,1207840,1076768,945696,814624,683552,552480,421408,290336,159264,28167])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c11 : CoarseCellCertDP := ⟨27008, 27392, 16, 16, 152, 536, 959, 822, 272, 840, 13814619, ⟨14362734563,5841⟩, ⟨13246690189,(-5871)⟩, ⟨35776660864,(-5867)⟩, 2925762, 2, 1, cc5_c11_fw, cc5_c11_sw, 5588235645, 2026473448, 3872754283, (⟨52768676861,5768⟩, ⟨70214001432,5772⟩), (⟨14050313591,2883⟩, ⟨18695347265,2887⟩), (⟨61164286663,(-7)⟩, ⟨81385199834,(-3)⟩), [⟨4, ⟨92760128930,(-11)⟩, ⟨22980870731,1238⟩, ⟨61250289771,(-11)⟩, ⟨43079316065,2699⟩, 88⟩, ⟨2, ⟨92760128930,(-11)⟩, ⟨22980870731,1238⟩, ⟨61250289771,(-11)⟩, ⟨43079316065,2699⟩, 89⟩, ⟨4, ⟨49513753100,(-11)⟩, ⟨92986428801,1584⟩, ⟨48221595080,(-11)⟩, ⟨20379201066,2339⟩, 90⟩, ⟨2, ⟨49513753100,(-11)⟩, ⟨92986428801,1584⟩, ⟨48221595080,(-11)⟩, ⟨20379201066,2339⟩, 91⟩, ⟨4, ⟨39325350260,(-11)⟩, ⟨49991480980,1851⟩, ⟨39478479543,(-11)⟩, ⟨60598476738,2165⟩, 92⟩, ⟨2, ⟨39325350260,(-11)⟩, ⟨49991480980,1851⟩, ⟨39478479543,(-11)⟩, ⟨60598476738,2165⟩, 93⟩, ⟨6, ⟨30429071823,(-11)⟩, ⟨17952509036,2032⟩, ⟨30429071823,(-11)⟩, ⟨17952509036,2032⟩, 94⟩, ⟨2, ⟨30429071823,(-11)⟩, ⟨17952509036,2032⟩, ⟨30429071823,(-11)⟩, ⟨17952509036,2032⟩, 95⟩], 1, 31023572⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c11_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p03_l0 : List CoarseCellCertDP := [cc5_c9]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p03_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 26256 26624 cc5_p03_l0 = true := checkCoarseListDP_singleton rfl rfl cc5_c9_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p03_s1 : List CoarseCellCertDP := [cc5_c10]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p03_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 26624 27008 cc5_p03_s1 = true := checkCoarseListDP_singleton rfl rfl cc5_c10_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p03_l1 : List CoarseCellCertDP := cc5_p03_l0 ++ cc5_p03_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p03_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 26256 27008 cc5_p03_l1 = true := checkCoarseListDP_append cc5_p03_l0_ok cc5_p03_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p03_s2 : List CoarseCellCertDP := [cc5_c11]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p03_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 27008 27392 cc5_p03_s2 = true := checkCoarseListDP_singleton rfl rfl cc5_c11_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p03_l2 : List CoarseCellCertDP := cc5_p03_l1 ++ cc5_p03_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p03_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 26256 27392 cc5_p03_l2 = true := checkCoarseListDP_append cc5_p03_l1_ok cc5_p03_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_p03_cells : List CoarseCellCertDP := cc5_p03_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_p03_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 26256 27392 cc5_p03_cells = true := cc5_p03_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

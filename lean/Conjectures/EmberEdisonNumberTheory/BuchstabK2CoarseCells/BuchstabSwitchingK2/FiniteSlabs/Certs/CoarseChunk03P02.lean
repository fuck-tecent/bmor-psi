import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P02 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc3_c6_fw : WitRunTree := (wB (wL [1367072,1301536,1236000,1170464,1104928,1039392,973856,908320,842784,777248,711684,700418,699906]) (wL [695298,688130,687618,683010,675842,675330,670722,663554,663042,658434,651266,650754,646658,640018]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c6_sw : WitRunTree := (wL [1364996,1355296,1224224,1093152,962080,831008,699936,568864,437792,306720,175648,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c6 : CoarseCellCertDP := ⟨12984, 13152, 8, 8, 144, 516, 959, 790, 260, 811, 22778097, ⟨21317957060,2794⟩, ⟨11629140888,(-2826)⟩, ⟨15099276529,(-2822)⟩, 6247494, 2, 1, cc3_c6_fw, cc3_c6_sw, 5538461881, 2005470906, 3880460133, (⟨13859238286,2765⟩, ⟨88560532648,2768⟩), (⟨10759204243,1381⟩, ⟨68751315113,1384⟩), (⟨28900840350,(-7)⟩, ⟨18467636984,(-3)⟩), [⟨4, ⟨93454974828,(-11)⟩, ⟨86698403884,588⟩, ⟨61152802504,(-11)⟩, ⟨33071633784,1292⟩, 48⟩, ⟨2, ⟨93454974828,(-11)⟩, ⟨86698403884,588⟩, ⟨61152802504,(-11)⟩, ⟨33071633784,1292⟩, 49⟩, ⟨4, ⟨49720012641,(-11)⟩, ⟨48282424102,756⟩, ⟨47977968111,(-11)⟩, ⟨85492907586,1117⟩, 50⟩, ⟨2, ⟨49720012641,(-11)⟩, ⟨48282424102,756⟩, ⟨47977968111,(-11)⟩, ⟨85492907586,1117⟩, 51⟩, ⟨4, ⟨39459127170,(-11)⟩, ⟨67521662212,885⟩, ⟨39092326306,(-11)⟩, ⟨68085584781,1033⟩, 52⟩, ⟨2, ⟨39459127170,(-11)⟩, ⟨67521662212,885⟩, ⟨39092326306,(-11)⟩, ⟨68085584781,1033⟩, 53⟩, ⟨6, ⟨29824083876,(-11)⟩, ⟨12374049859,969⟩, ⟨29824083876,(-11)⟩, ⟨12374049859,969⟩, 54⟩, ⟨2, ⟨29824083876,(-11)⟩, ⟨12374049859,969⟩, ⟨29824083876,(-11)⟩, ⟨12374049859,969⟩, 55⟩], 1, 37313057⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c6_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c6 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c7_fw : WitRunTree := (wL [1381408,1315872,1250336,1184796,1125408,1059872,994336,928800,863264,797728,732192,666648])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c7_sw : WitRunTree := (wL [1355296,1224224,1093152,962080,831008,699936,568864,437792,306720,175648,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c7 : CoarseCellCertDP := ⟨13152, 13344, 8, 8, 148, 520, 959, 800, 264, 822, 24802040, ⟨36181076364,2832⟩, ⟨39510316158,(-2863)⟩, ⟨51963967812,(-2859)⟩, 6078641, 2, 1, cc3_c7_fw, cc3_c7_sw, 5606060956, 2038004494, 3942183926, (⟨76788805878,2799⟩, ⟨49682357404,2803⟩), (⟨25715214524,1398⟩, ⟨16637743798,1402⟩), (⟨29345478449,(-7)⟩, ⟨18986524557,(-3)⟩), [⟨4, ⟨92602146358,(-11)⟩, ⟨76338116581,595⟩, ⟨61602735735,(-11)⟩, ⟨78418505454,1309⟩, 56⟩, ⟨2, ⟨92602146358,(-11)⟩, ⟨76338116581,595⟩, ⟨61602735735,(-11)⟩, ⟨78418505454,1309⟩, 57⟩, ⟨4, ⟨49466520628,(-11)⟩, ⟨42685552847,763⟩, ⟨48759022796,(-11)⟩, ⟨20451374683,1135⟩, 58⟩, ⟨2, ⟨49466520628,(-11)⟩, ⟨42685552847,763⟩, ⟨48759022796,(-11)⟩, ⟨20451374683,1135⟩, 59⟩, ⟨4, ⟨39294671929,(-11)⟩, ⟨59750429046,892⟩, ⟨40198946467,(-11)⟩, ⟨16480015056,1051⟩, 60⟩, ⟨2, ⟨39294671929,(-11)⟩, ⟨59750429046,892⟩, ⟨40198946467,(-11)⟩, ⟨16480015056,1051⟩, 61⟩, ⟨6, ⟨31432577830,(-11)⟩, ⟨30697571900,986⟩, ⟨31432577830,(-11)⟩, ⟨30697571900,986⟩, 62⟩, ⟨2, ⟨31432577830,(-11)⟩, ⟨30697571900,986⟩, ⟨31432577830,(-11)⟩, ⟨30697571900,986⟩, 63⟩], 1, 15949499⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c7_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c7 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c8_fw : WitRunTree := (wL [1405984,1340448,1274912,1209376,1143815,1127456,1061920,996384,930848,865312,799776,734240,668693])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c8_sw : WitRunTree := (wL [1355296,1224224,1093152,962080,831008,699936,568864,437792,306720,175648,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_c8 : CoarseCellCertDP := ⟨13344, 13536, 8, 8, 148, 528, 959, 812, 268, 834, 23768528, ⟨17813746373,2874⟩, ⟨80249113248,(-2905)⟩, ⟨10708441672,(-2900)⟩, 6078641, 2, 1, cc3_c8_fw, cc3_c8_sw, 5522388416, 2038814848, 3978676159, (⟨37806648257,2841⟩, ⟨24823845246,2845⟩), (⟨18317087603,1419⟩, ⟨12026999721,1423⟩), (⟨29790125587,(-7)⟩, ⟨19560196461,(-3)⟩), [⟨4, ⟨93264258755,(-11)⟩, ⟨24572213381,603⟩, ⟨61635083216,(-11)⟩, ⟨55053087440,1330⟩, 64⟩, ⟨2, ⟨93264258755,(-11)⟩, ⟨24572213381,603⟩, ⟨61635083216,(-11)⟩, ⟨55053087440,1330⟩, 65⟩, ⟨4, ⟨49663639849,(-11)⟩, ⟨56227248165,774⟩, ⟨48711969720,(-11)⟩, ⟨25359110205,1152⟩, 66⟩, ⟨2, ⟨49663639849,(-11)⟩, ⟨56227248165,774⟩, ⟨48711969720,(-11)⟩, ⟨25359110205,1152⟩, 67⟩, ⟨4, ⟨39422595704,(-11)⟩, ⟨47334304254,906⟩, ⟨40077836307,(-11)⟩, ⟨31828264829,1066⟩, 68⟩, ⟨2, ⟨39422595704,(-11)⟩, ⟨47334304254,906⟩, ⟨40077836307,(-11)⟩, ⟨31828264829,1066⟩, 69⟩, ⟨6, ⟨31204851002,(-11)⟩, ⟨24064096462,1000⟩, ⟨31204851002,(-11)⟩, ⟨24064096462,1000⟩, 70⟩, ⟨2, ⟨31204851002,(-11)⟩, ⟨24064096462,1000⟩, ⟨31204851002,(-11)⟩, ⟨24064096462,1000⟩, 71⟩], 1, 13128753⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_c8_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc3_envTab cc3_c8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p02_l0 : List CoarseCellCertDP := [cc3_c6]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p02_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 12984 13152 cc3_p02_l0 = true := checkCoarseListDP_singleton rfl rfl cc3_c6_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p02_s1 : List CoarseCellCertDP := [cc3_c7]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p02_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 13152 13344 cc3_p02_s1 = true := checkCoarseListDP_singleton rfl rfl cc3_c7_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p02_l1 : List CoarseCellCertDP := cc3_p02_l0 ++ cc3_p02_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p02_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 12984 13344 cc3_p02_l1 = true := checkCoarseListDP_append cc3_p02_l0_ok cc3_p02_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p02_s2 : List CoarseCellCertDP := [cc3_c8]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p02_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 13344 13536 cc3_p02_s2 = true := checkCoarseListDP_singleton rfl rfl cc3_c8_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc3_p02_l2 : List CoarseCellCertDP := cc3_p02_l1 ++ cc3_p02_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc3_p02_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 12984 13536 cc3_p02_l2 = true := checkCoarseListDP_append cc3_p02_l1_ok cc3_p02_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc3_p02_cells : List CoarseCellCertDP := cc3_p02_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc3_p02_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 12984 13536 cc3_p02_cells = true := cc3_p02_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

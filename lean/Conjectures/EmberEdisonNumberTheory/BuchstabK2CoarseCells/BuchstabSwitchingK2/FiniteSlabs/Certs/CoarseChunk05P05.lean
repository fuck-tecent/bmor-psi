import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P05 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc5_c15_fw : WitRunTree := (wL [1494041,1444896,1379360,1313824,1248288,1182752,1117216,1051680,986144,920608,855072,789536,723999])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c15_sw : WitRunTree := (wL [1306144,1175072,1044000,912928,781856,650784,519712,388640,257568,126495])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c15 : CoarseCellCertDP := ⟨28608, 29056, 16, 16, 160, 568, 959, 870, 288, 890, 14145845, ⟨41205792778,6188⟩, ⟨51144472589,(-6219)⟩, ⟨14631410718,(-6214)⟩, 2779471, 2, 1, cc5_c15_fw, cc5_c15_sw, 5555555931, 2024290164, 3922625823, (⟨18219577694,6102⟩, ⟨25642233647,6106⟩), (⟨87416393784,3049⟩, ⟨12302983262,3054⟩), (⟨64762519081,(-7)⟩, ⟨91146769355,(-3)⟩), [⟨4, ⟨93050480359,(-11)⟩, ⟨15318720110,1311⟩, ⟨61391511995,(-11)⟩, ⟨25371727166,2866⟩, 120⟩, ⟨2, ⟨93050480359,(-11)⟩, ⟨15318720110,1311⟩, ⟨61391511995,(-11)⟩, ⟨25371727166,2866⟩, 121⟩, ⟨4, ⟨49600234698,(-11)⟩, ⟨29624887896,1679⟩, ⟨48386499037,(-11)⟩, ⟨36806531354,2483⟩, 122⟩, ⟨2, ⟨49600234698,(-11)⟩, ⟨29624887896,1679⟩, ⟨48386499037,(-11)⟩, ⟨36806531354,2483⟩, 123⟩, ⟨4, ⟨39381479061,(-11)⟩, ⟨75666351505,1962⟩, ⟨39669241612,(-11)⟩, ⟨15842365469,2299⟩, 124⟩, ⟨2, ⟨39381479061,(-11)⟩, ⟨75666351505,1962⟩, ⟨39669241612,(-11)⟩, ⟨15842365469,2299⟩, 125⟩, ⟨6, ⟨30664148611,(-11)⟩, ⟨21591267988,2157⟩, ⟨30664148611,(-11)⟩, ⟨21591267988,2157⟩, 126⟩, ⟨2, ⟨30664148611,(-11)⟩, ⟨21591267988,2157⟩, ⟨30664148611,(-11)⟩, ⟨21591267988,2157⟩, 127⟩], 1, 11617378⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c15_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c15 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c16_fw : WitRunTree := (wL [1514520,1467424,1401888,1336352,1270816,1205280,1139744,1074208,1008672,943136,877600,812064,746528,680964])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c16_sw : WitRunTree := (wL [1289760,1158688,1027616,896544,765472,634400,503328,372256,241184,110094,50178,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c16 : CoarseCellCertDP := ⟨29056, 29504, 16, 16, 164, 576, 959, 884, 292, 904, 15319464, ⟨80831496039,6285⟩, ⟨27387913511,(-6316)⟩, ⟨79578321497,(-6312)⟩, 2711677, 2, 1, cc5_c16_fw, cc5_c16_sw, 5616438737, 1995278674, 3903876371, (⟨34874039306,6199⟩, ⟨49862901400,6203⟩), (⟨38776246389,3098⟩, ⟨55442277087,3102⟩), (⟨65662080609,(-7)⟩, ⟨93883642855,(-3)⟩), [⟨4, ⟨92585835510,(-11)⟩, ⟨38466305815,1332⟩, ⟨61424284237,(-11)⟩, ⟨12498332380,2908⟩, 128⟩, ⟨2, ⟨92585835510,(-11)⟩, ⟨38466305815,1332⟩, ⟨61424284237,(-11)⟩, ⟨12498332380,2908⟩, 129⟩, ⟨4, ⟨49461637003,(-11)⟩, ⟨30605792365,1704⟩, ⟨48501220913,(-11)⟩, ⟨32130634471,2521⟩, 130⟩, ⟨2, ⟨49461637003,(-11)⟩, ⟨30605792365,1704⟩, ⟨48501220913,(-11)⟩, ⟨32130634471,2521⟩, 131⟩, ⟨4, ⟨39291498992,(-11)⟩, ⟨47071301884,1990⟩, ⟨39862429681,(-11)⟩, ⟨21638681299,2335⟩, 132⟩, ⟨2, ⟨39291498992,(-11)⟩, ⟨47071301884,1990⟩, ⟨39862429681,(-11)⟩, ⟨21638681299,2335⟩, 133⟩, ⟨6, ⟨30974399785,(-11)⟩, ⟨12083943571,2192⟩, ⟨30974399785,(-11)⟩, ⟨12083943571,2192⟩, 134⟩, ⟨2, ⟨30974399785,(-11)⟩, ⟨12083943571,2192⟩, ⟨30974399785,(-11)⟩, ⟨12083943571,2192⟩, 135⟩], 1, 24370505⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c16_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c17_fw : WitRunTree := (wL [1543200,1477640,1463328,1397792,1332256,1266720,1201184,1135648,1070112,1004576,939040,873504,807968,742428])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c17_sw : WitRunTree := (wL [1289760,1158688,1027616,896544,765472,634400,503328,372256,241184,110094,50178,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c17 : CoarseCellCertDP := ⟨29504, 29952, 16, 16, 164, 584, 959, 898, 296, 918, 14140001, ⟨15471944233,6383⟩, ⟨14308529440,(-6413)⟩, ⟨42215885259,(-6409)⟩, 2711677, 2, 1, cc5_c17_fw, cc5_c17_sw, 5540540929, 1967515598, 3976233711, (⟨66752294589,6296⟩, ⟨96937682203,6300⟩), (⟨17197173148,3147⟩, ⟨24973734846,3151⟩), (⟨66561632411,(-7)⟩, ⟨96660802588,(-3)⟩), [⟨4, ⟨93184198956,(-11)⟩, ⟨39545357017,1347⟩, ⟨61646593475,(-11)⟩, ⟨54878599765,2956⟩, 136⟩, ⟨2, ⟨93184198956,(-11)⟩, ⟨39545357017,1347⟩, ⟨61646593475,(-11)⟩, ⟨54878599765,2956⟩, 137⟩, ⟨4, ⟨49639921374,(-11)⟩, ⟨52874186690,1726⟩, ⟨48740099405,(-11)⟩, ⟨44200417016,2562⟩, 138⟩, ⟨2, ⟨49639921374,(-11)⟩, ⟨52874186690,1726⟩, ⟨48740099405,(-11)⟩, ⟨44200417016,2562⟩, 139⟩, ⟨4, ⟨39407218324,(-11)⟩, ⟨29436097595,2018⟩, ⟨40121900716,(-11)⟩, ⟨72625938865,2372⟩, 140⟩, ⟨2, ⟨39407218324,(-11)⟩, ⟨29436097595,2018⟩, ⟨40121900716,(-11)⟩, ⟨72625938865,2372⟩, 141⟩, ⟨6, ⟨31272638680,(-11)⟩, ⟨67597225122,2226⟩, ⟨31272638680,(-11)⟩, ⟨67597225122,2226⟩, 142⟩, ⟨2, ⟨31272638680,(-11)⟩, ⟨67597225122,2226⟩, ⟨31272638680,(-11)⟩, ⟨67597225122,2226⟩, 143⟩], 1, 21739835⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c17_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c17 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p05_l0 : List CoarseCellCertDP := [cc5_c15]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p05_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 28608 29056 cc5_p05_l0 = true := checkCoarseListDP_singleton rfl rfl cc5_c15_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p05_s1 : List CoarseCellCertDP := [cc5_c16]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p05_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 29056 29504 cc5_p05_s1 = true := checkCoarseListDP_singleton rfl rfl cc5_c16_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p05_l1 : List CoarseCellCertDP := cc5_p05_l0 ++ cc5_p05_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p05_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 28608 29504 cc5_p05_l1 = true := checkCoarseListDP_append cc5_p05_l0_ok cc5_p05_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p05_s2 : List CoarseCellCertDP := [cc5_c17]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p05_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 29504 29952 cc5_p05_s2 = true := checkCoarseListDP_singleton rfl rfl cc5_c17_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p05_l2 : List CoarseCellCertDP := cc5_p05_l1 ++ cc5_p05_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p05_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 28608 29952 cc5_p05_l2 = true := checkCoarseListDP_append cc5_p05_l1_ok cc5_p05_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_p05_cells : List CoarseCellCertDP := cc5_p05_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_p05_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 28608 29952 cc5_p05_cells = true := cc5_p05_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

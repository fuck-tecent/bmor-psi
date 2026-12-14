import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P05 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc1_c15_fw : WitRunTree := (wB (wB (wL [1438752,1373216,1307680,1242144,1176608,1111072,1045536,980000]) (wL [914457,860162,859650,855042,847874,847362,842754,835586,835074])) (wB (wL [830466,823298,822786,818178,811010,810498,805890,798722,798210]) (wL [793602,786434,785922,781314,774146,773634,769026,762912,697371])))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c15_sw : WitRunTree := (wL [1338912,1207840,1076768,945696,814624,683552,552480,421408,290336,159252,74754,69137])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c15 : CoarseCellCertDP := ⟨6816, 6916, 4, 4, 152, 540, 959, 829, 276, 855, 20347485, ⟨92717329881,1456⟩, ⟨14572341524,(-1487)⟩, ⟨99325079828,(-1484)⟩, 11532045, 2, 1, cc1_c15_fw, cc1_c15_sw, 5507246734, 2145312761, 3986994374, (⟨11727723053,1437⟩, ⟨39076773213,1440⟩), (⟨53922404674,716⟩, ⟨17966945238,720⟩), (⟨15745715513,(-7)⟩, ⟨52464724090,(-4)⟩), [⟨4, ⟨93082589420,(-11)⟩, ⟨67707324660,303⟩, ⟨61527508198,(-11)⟩, ⟨33194097416,674⟩, 120⟩, ⟨2, ⟨93082589420,(-11)⟩, ⟨67707324660,303⟩, ⟨61527508198,(-11)⟩, ⟨33194097416,674⟩, 121⟩, ⟨4, ⟨49609772566,(-11)⟩, ⟨15156157242,391⟩, ⟨48580734124,(-11)⟩, ⟨26611892608,583⟩, 122⟩, ⟨2, ⟨49609772566,(-11)⟩, ⟨15156157242,391⟩, ⟨48580734124,(-11)⟩, ⟨26611892608,583⟩, 123⟩, ⟨4, ⟨39387666014,(-11)⟩, ⟨30400848448,458⟩, ⟨39921836444,(-11)⟩, ⟨33743868156,539⟩, 124⟩, ⟨2, ⟨39387666014,(-11)⟩, ⟨30400848448,458⟩, ⟨39921836444,(-11)⟩, ⟨33743868156,539⟩, 125⟩, ⟨6, ⟨31008351779,(-11)⟩, ⟨52144828216,505⟩, ⟨31008351779,(-11)⟩, ⟨52144828216,505⟩, 126⟩, ⟨2, ⟨31008351779,(-11)⟩, ⟨52144828216,505⟩, ⟨31008351779,(-11)⟩, ⟨52144828216,505⟩, 127⟩], 1, 10171672⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c15_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c15 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c16_fw : WitRunTree := (wL [1457184,1391648,1326112,1260576,1195038,1131552,1066016,1000480,934944,869408,803872,738336,672778])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c16_sw : WitRunTree := (wL [1322528,1191456,1060384,929312,798240,667168,536096,405024,273952,142880,11779])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c16 : CoarseCellCertDP := ⟨6916, 7024, 4, 4, 156, 548, 959, 842, 280, 868, 21960880, ⟨39987643125,1479⟩, ⟨28846047592,(-1509)⟩, ⟨19949926516,(-1505)⟩, 11236350, 2, 1, cc1_c16_fw, cc1_c16_sw, 5571428938, 2128345260, 3926896439, (⟨44929000843,1459⟩, ⟨15203973886,1463⟩), (⟨10707174845,728⟩, ⟨36233079676,731⟩), (⟨15973920339,(-7)⟩, ⟨54055746428,(-4)⟩), [⟨4, ⟨92593573681,(-11)⟩, ⟨15095797476,309⟩, ⟨61509072339,(-11)⟩, ⟨32337303163,684⟩, 128⟩, ⟨2, ⟨92593573681,(-11)⟩, ⟨15095797476,309⟩, ⟨61509072339,(-11)⟩, ⟨32337303163,684⟩, 129⟩, ⟨4, ⟨49463954058,(-11)⟩, ⟨27111355754,397⟩, ⟨48623798258,(-11)⟩, ⟨29933504997,592⟩, 130⟩, ⟨2, ⟨49463954058,(-11)⟩, ⟨27111355754,397⟩, ⟨48623798258,(-11)⟩, ⟨29933504997,592⟩, 131⟩, ⟨4, ⟨39293004429,(-11)⟩, ⟨26949605075,465⟩, ⟨40022571932,(-11)⟩, ⟨13437549900,548⟩, 132⟩, ⟨2, ⟨39293004429,(-11)⟩, ⟨26949605075,465⟩, ⟨40022571932,(-11)⟩, ⟨13437549900,548⟩, 133⟩, ⟨6, ⟨31192806703,(-11)⟩, ⟨93622917136,513⟩, ⟨31192806703,(-11)⟩, ⟨93622917136,513⟩, 134⟩, ⟨2, ⟨31192806703,(-11)⟩, ⟨93622917136,513⟩, ⟨31192806703,(-11)⟩, ⟨93622917136,513⟩, 135⟩], 1, 33221324⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c16_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c17_fw : WitRunTree := (wB (wB (wL [1483808,1418272,1352736,1287200,1221664,1156128,1090592,1025056,959520]) (wL [893964,866306,865794,861186,854018,853506,848898,841730,841218])) (wB (wL [836610,829442,828930,824322,817154,816642,812034,804866,804354]) (wL [799746,792578,792066,787458,780290,779778,775170,769056,703512])))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c17_sw : WitRunTree := (wL [1322528,1191456,1060384,929312,798240,667168,536096,405024,273952,142880,11779])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c17 : CoarseCellCertDP := ⟨7024, 7136, 4, 4, 156, 560, 959, 855, 284, 881, 20930797, ⟨10554736332,1502⟩, ⟨10190237192,(-1532)⟩, ⟨71576226034,(-1529)⟩, 11236350, 2, 1, cc1_c17_fw, cc1_c17_sw, 5492958120, 2112070437, 3902137784, (⟨17212336170,1482⟩, ⟨59141587081,1485⟩), (⟨21256506089,739⟩, ⟨73037354922,742⟩), (⟨16202124747,(-7)⟩, ⟨55670500631,(-4)⟩), [⟨4, ⟨93532214098,(-11)⟩, ⟨64817595334,314⟩, ⟨61157480074,(-11)⟩, ⟨46500722076,696⟩, 136⟩, ⟨2, ⟨93532214098,(-11)⟩, ⟨64817595334,314⟩, ⟨61157480074,(-11)⟩, ⟨46500722076,696⟩, 137⟩, ⟨4, ⟨49742791890,(-11)⟩, ⟨59435595082,405⟩, ⟨47973713219,(-11)⟩, ⟨65513269965,601⟩, 138⟩, ⟨2, ⟨49742791890,(-11)⟩, ⟨59435595082,405⟩, ⟨47973713219,(-11)⟩, ⟨65513269965,601⟩, 139⟩, ⟨4, ⟨39473882277,(-11)⟩, ⟨71715755086,475⟩, ⟨39079570085,(-11)⟩, ⟨12852373576,556⟩, 140⟩, ⟨2, ⟨39473882277,(-11)⟩, ⟨71715755086,475⟩, ⟨39079570085,(-11)⟩, ⟨12852373576,556⟩, 141⟩, ⟨6, ⟨29798608055,(-11)⟩, ⟨79475890599,520⟩, ⟨29798608055,(-11)⟩, ⟨79475890599,520⟩, 142⟩, ⟨2, ⟨29798608055,(-11)⟩, ⟨79475890599,520⟩, ⟨29798608055,(-11)⟩, ⟨79475890599,520⟩, 143⟩], 1, 21453388⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c17_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c17 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p05_l0 : List CoarseCellCertDP := [cc1_c15]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p05_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6816 6916 cc1_p05_l0 = true := checkCoarseListDP_singleton rfl rfl cc1_c15_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p05_s1 : List CoarseCellCertDP := [cc1_c16]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p05_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6916 7024 cc1_p05_s1 = true := checkCoarseListDP_singleton rfl rfl cc1_c16_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p05_l1 : List CoarseCellCertDP := cc1_p05_l0 ++ cc1_p05_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p05_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6816 7024 cc1_p05_l1 = true := checkCoarseListDP_append cc1_p05_l0_ok cc1_p05_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p05_s2 : List CoarseCellCertDP := [cc1_c17]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p05_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7024 7136 cc1_p05_s2 = true := checkCoarseListDP_singleton rfl rfl cc1_c17_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p05_l2 : List CoarseCellCertDP := cc1_p05_l1 ++ cc1_p05_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p05_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6816 7136 cc1_p05_l2 = true := checkCoarseListDP_append cc1_p05_l1_ok cc1_p05_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_p05_cells : List CoarseCellCertDP := cc1_p05_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_p05_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 6816 7136 cc1_p05_cells = true := cc1_p05_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

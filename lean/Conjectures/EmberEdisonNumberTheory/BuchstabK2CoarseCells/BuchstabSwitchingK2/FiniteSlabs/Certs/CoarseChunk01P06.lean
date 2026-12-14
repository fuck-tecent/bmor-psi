import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P06 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc1_c18_fw : WitRunTree := (wB (wB (wL [1504288,1438752,1373216,1307680,1242144,1176608,1111072,1045536,980000]) (wL [914454,866306,865794,861186,854018,853506,848898,841730,841218])) (wB (wL [836610,829442,828930,824322,817154,816642,812034,804866,804354]) (wL [799746,792578,792066,787458,780290,779778,775682,769056,703506])))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c18_sw : WitRunTree := (wL [1306144,1175072,1044000,912928,781856,650784,519712,388640,257568,126476,74754,69124,50178,44555])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c18 : CoarseCellCertDP := ⟨7136, 7248, 4, 4, 160, 568, 959, 868, 288, 895, 22426815, ⟨24178450278,1526⟩, ⟨49967637873,(-1557)⟩, ⟨35656906387,(-1553)⟩, 10955438, 2, 1, cc1_c18_fw, cc1_c18_sw, 5555555931, 2096453057, 3883838341, (⟨65940597576,1504⟩, ⟨23000080435,1508⟩), (⟨42191275588,750⟩, ⟨14716316926,754⟩), (⟨16430327362,(-7)⟩, ⟨57308981839,(-4)⟩), [⟨4, ⟨93050480359,(-11)⟩, ⟨14453011110,320⟩, ⟨61194240514,(-11)⟩, ⟨12325036925,707⟩, 144⟩, ⟨2, ⟨93050480359,(-11)⟩, ⟨14453011110,320⟩, ⟨61194240514,(-11)⟩, ⟨12325036925,707⟩, 145⟩, ⟨4, ⟨49600234698,(-11)⟩, ⟨10632630682,412⟩, ⟨48097342474,(-11)⟩, ⟨20064969688,611⟩, 146⟩, ⟨2, ⟨49600234698,(-11)⟩, ⟨10632630682,412⟩, ⟨48097342474,(-11)⟩, ⟨20064969688,611⟩, 147⟩, ⟨4, ⟨39381479061,(-11)⟩, ⟨63578235004,482⟩, ⟨39287664299,(-11)⟩, ⟨13951310259,565⟩, 148⟩, ⟨2, ⟨39381479061,(-11)⟩, ⟨63578235004,482⟩, ⟨39287664299,(-11)⟩, ⟨13951310259,565⟩, 149⟩, ⟨6, ⟨30136170328,(-11)⟩, ⟨38995736330,529⟩, ⟨30136170328,(-11)⟩, ⟨38995736330,529⟩, 150⟩, ⟨2, ⟨30136170328,(-11)⟩, ⟨38995736330,529⟩, ⟨30136170328,(-11)⟩, ⟨38995736330,529⟩, 151⟩], 1, 31269826⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c18_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c18 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c19_fw : WitRunTree := (wB (wB (wL [1524768,1459232,1393696,1328160,1262624,1197088,1131552,1066016,1000480]) (wL [934941,872450,871938,867330,860162,859650,855042,847874,847362])) (wB (wL [842754,835586,835074,830466,823298,822786,818178,811010,810498]) (wL [805890,798722,798210,793602,786434,785922,781314,775200,709647])))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c19_sw : WitRunTree := (wL [1289760,1158688,1027616,896544,765472,634400,503328,372256,241184,110107])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c19 : CoarseCellCertDP := ⟨7248, 7364, 4, 4, 164, 576, 959, 882, 292, 909, 24000823, ⟨54883249903,1550⟩, ⟨24486222275,(-1581)⟩, ⟨17747613906,(-1577)⟩, 10688230, 2, 1, cc1_c19_fw, cc1_c19_sw, 5616438737, 2066906303, 3914824606, (⟨13792527710,1529⟩, ⟨48880718205,1532⟩), (⟨61866932199,762⟩, ⟨21925640772,766⟩), (⟨16658528976,(-7)⟩, ⟨59037826691,(-4)⟩), [⟨4, ⟨92585835510,(-11)⟩, ⟨32232373300,325⟩, ⟨61278631733,(-11)⟩, ⟨88868691788,717⟩, 152⟩, ⟨2, ⟨92585835510,(-11)⟩, ⟨32232373300,325⟩, ⟨61278631733,(-11)⟩, ⟨88868691788,717⟩, 153⟩, ⟨4, ⟨49461637003,(-11)⟩, ⟨19022431239,418⟩, ⟨48288358856,(-11)⟩, ⟨16728070083,621⟩, 154⟩, ⟨2, ⟨49461637003,(-11)⟩, ⟨19022431239,418⟩, ⟨48288358856,(-11)⟩, ⟨16728070083,621⟩, 155⟩, ⟨4, ⟨39291498992,(-11)⟩, ⟨56367237682,489⟩, ⟨39582500427,(-11)⟩, ⟨41255486930,574⟩, 156⟩, ⟨2, ⟨39291498992,(-11)⟩, ⟨56367237682,489⟩, ⟨39582500427,(-11)⟩, ⟨41255486930,574⟩, 157⟩, ⟨6, ⟨30589664726,(-11)⟩, ⟨52202091120,538⟩, ⟨30589664726,(-11)⟩, ⟨52202091120,538⟩, 158⟩, ⟨2, ⟨30589664726,(-11)⟩, ⟨52202091120,538⟩, ⟨30589664726,(-11)⟩, ⟨52202091120,538⟩, 159⟩], 1, 10191525⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c19_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c19 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c20_fw : WitRunTree := (wL [1555488,1489952,1424416,1358880,1293344,1227804,1168416,1102880,1037344,971808,906272,840736,775200,709640])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c20_sw : WitRunTree := (wL [1289760,1158688,1027616,896544,765472,634400,503328,372256,241184,110107])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c20 : CoarseCellCertDP := ⟨7364, 7484, 4, 4, 164, 584, 959, 896, 296, 924, 22827845, ⟨41662653035,1576⟩, ⟨15843161055,(-1606)⟩, ⟨11666903801,(-1602)⟩, 10688230, 2, 1, cc1_c20_fw, cc1_c20_sw, 5540540929, 2038681870, 3987280002, (⟨28849271557,1553⟩, ⟨10385737761,1557⟩), (⟨90701199429,774⟩, ⟨32652431795,778⟩), (⟨16886731741,(-7)⟩, ⟨60792234268,(-4)⟩), [⟨4, ⟨93184198956,(-11)⟩, ⟨18339788966,329⟩, ⟨61599083338,(-11)⟩, ⟨95465935802,730⟩, 160⟩, ⟨2, ⟨93184198956,(-11)⟩, ⟨18339788966,329⟩, ⟨61599083338,(-11)⟩, ⟨95465935802,730⟩, 161⟩, ⟨4, ⟨49639921374,(-11)⟩, ⟨69150924446,423⟩, ⟨48670781739,(-11)⟩, ⟨23963707548,632⟩, 162⟩, ⟨2, ⟨49639921374,(-11)⟩, ⟨69150924446,423⟩, ⟨48670781739,(-11)⟩, ⟨23963707548,632⟩, 163⟩, ⟨4, ⟨39407218324,(-11)⟩, ⟨50236068638,496⟩, ⟨40030950476,(-11)⟩, ⟨74083956330,584⟩, 164⟩, ⟨2, ⟨39407218324,(-11)⟩, ⟨50236068638,496⟩, ⟨40030950476,(-11)⟩, ⟨74083956330,584⟩, 165⟩, ⟨6, ⟨31148232631,(-11)⟩, ⟨19055712632,548⟩, ⟨31148232631,(-11)⟩, ⟨19055712632,548⟩, 166⟩, ⟨2, ⟨31148232631,(-11)⟩, ⟨19055712632,548⟩, ⟨31148232631,(-11)⟩, ⟨19055712632,548⟩, 167⟩], 1, 11346406⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c20_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c20 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p06_l0 : List CoarseCellCertDP := [cc1_c18]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p06_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7136 7248 cc1_p06_l0 = true := checkCoarseListDP_singleton rfl rfl cc1_c18_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p06_s1 : List CoarseCellCertDP := [cc1_c19]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p06_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7248 7364 cc1_p06_s1 = true := checkCoarseListDP_singleton rfl rfl cc1_c19_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p06_l1 : List CoarseCellCertDP := cc1_p06_l0 ++ cc1_p06_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p06_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7136 7364 cc1_p06_l1 = true := checkCoarseListDP_append cc1_p06_l0_ok cc1_p06_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p06_s2 : List CoarseCellCertDP := [cc1_c20]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p06_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7364 7484 cc1_p06_s2 = true := checkCoarseListDP_singleton rfl rfl cc1_c20_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p06_l2 : List CoarseCellCertDP := cc1_p06_l1 ++ cc1_p06_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p06_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7136 7484 cc1_p06_l2 = true := checkCoarseListDP_append cc1_p06_l1_ok cc1_p06_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_p06_cells : List CoarseCellCertDP := cc1_p06_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_p06_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7136 7484 cc1_p06_cells = true := cc1_p06_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

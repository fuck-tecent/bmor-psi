import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P06 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc5_c18_fw : WitRunTree := (wL [1563680,1498119,1485856,1420320,1354784,1289248,1223712,1158176,1092640,1027104,961568,896032,830496,764960,699397])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c18_sw : WitRunTree := (wL [1273376,1142304,1011232,880160,749088,618016,486944,355872,224800,93719])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c18 : CoarseCellCertDP := ⟨29952, 30400, 16, 16, 168, 596, 959, 911, 300, 932, 15254274, ⟨30332759814,6480⟩, ⟨76576708617,(-6511)⟩, ⟨22936255766,(-6506)⟩, 2647112, 2, 1, cc5_c18_fw, cc5_c18_sw, 5600000390, 1954372966, 3859351326, (⟨14378660678,6387⟩, ⟨21179767179,6391⟩), (⟨25580742581,3192⟩, ⟨37680433822,3196⟩), (⟨67461179465,(-7)⟩, ⟨99370317352,(-3)⟩), [⟨4, ⟨93021403204,(-11)⟩, ⟨31840276204,1376⟩, ⟨61126449153,(-11)⟩, ⟨26791274234,2998⟩, 144⟩, ⟨2, ⟨93021403204,(-11)⟩, ⟨31840276204,1376⟩, ⟨61126449153,(-11)⟩, ⟨26791274234,2998⟩, 145⟩, ⟨4, ⟨49591592998,(-11)⟩, ⟨71799524585,1762⟩, ⟨48001987136,(-11)⟩, ⟨67059573630,2596⟩, 146⟩, ⟨2, ⟨49591592998,(-11)⟩, ⟨71799524585,1762⟩, ⟨48001987136,(-11)⟩, ⟨67059573630,2596⟩, 147⟩, ⟨4, ⟨39375872842,(-11)⟩, ⟨14481211975,2060⟩, ⟨39164194541,(-11)⟩, ⟨26603022760,2403⟩, 148⟩, ⟨2, ⟨39375872842,(-11)⟩, ⟨14481211975,2060⟩, ⟨39164194541,(-11)⟩, ⟨26603022760,2403⟩, 149⟩, ⟨6, ⟨29967306186,(-11)⟩, ⟨40388608276,2254⟩, ⟨29967306186,(-11)⟩, ⟨40388608276,2254⟩, 150⟩, ⟨2, ⟨29967306186,(-11)⟩, ⟨40388608276,2254⟩, ⟨29967306186,(-11)⟩, ⟨40388608276,2254⟩, 151⟩], 1, 34884143⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c18_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c18 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c19_fw : WitRunTree := (wL [1584160,1518599,1506336,1440800,1375264,1309728,1244192,1178656,1113120,1047584,982048,916512,850976,785440,719877])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c19_sw : WitRunTree := (wL [1256992,1125920,994848,863776,732704,601632,470560,339488,208416,77331])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c19 : CoarseCellCertDP := ⟨30400, 30720, 16, 16, 172, 600, 959, 925, 308, 946, 16432673, ⟨59434087489,6577⟩, ⟨40959293930,(-6608)⟩, ⟨12451625355,(-6603)⟩, 2585548, 2, 1, cc5_c19_fw, cc5_c19_sw, 5584415989, 2091721163, 3831496734, (⟨27522151505,6484⟩, ⟨41156625361,6488⟩), (⟨11490150862,3241⟩, ⟨17182371600,3245⟩), (⟨69260327408,(-7)⟩, ⟨10357189361,(-2)⟩), [⟨4, ⟨92289750721,(-11)⟩, ⟨24944272016,1390⟩, ⟨61331130530,(-11)⟩, ⟨16760694630,3026⟩, 152⟩, ⟨2, ⟨92289750721,(-11)⟩, ⟨24944272016,1390⟩, ⟨61331130530,(-11)⟩, ⟨16760694630,3026⟩, 153⟩, ⟨4, ⟨49372754603,(-11)⟩, ⟨56444845479,1776⟩, ⟨48408065362,(-11)⟩, ⟨42166362667,2624⟩, 154⟩, ⟨2, ⟨49372754603,(-11)⟩, ⟨56444845479,1776⟩, ⟨48408065362,(-11)⟩, ⟨42166362667,2624⟩, 155⟩, ⟨4, ⟨39233720650,(-11)⟩, ⟨11393512505,2074⟩, ⟨39767165690,(-11)⟩, ⟨16842760279,2431⟩, 156⟩, ⟨2, ⟨39233720650,(-11)⟩, ⟨11393512505,2074⟩, ⟨39767165690,(-11)⟩, ⟨16842760279,2431⟩, 157⟩, ⟨6, ⟨30872354673,(-11)⟩, ⟨25943453056,2282⟩, ⟨30872354673,(-11)⟩, ⟨25943453056,2282⟩, 158⟩, ⟨2, ⟨30872354673,(-11)⟩, ⟨25943453056,2282⟩, ⟨30872354673,(-11)⟩, ⟨25943453056,2282⟩, 159⟩], 1, 114056367⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c19_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c19 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c20_fw : WitRunTree := (wB (wB (wB (wB (wL [795650,793602,791554,789506,787458,785410,783362,781314,779266,777218,775170,773122,771074]) (wL [769026,766978,764930,762882,760834,758786,756738,754690,752642,750594,748546,746498,744450,742402])) (wB (wL [740354,738306,736258,734210,732162,730114,728066,726018,723970,721922,719874,717826,715778]) (wL [713730,711682,709634,707586,705538,703490,701442,699394,697346,695298,693250,691202,689154,687106]))) (wB (wB (wL [685058,683010,680962,678914,676866,674818,672770,670722,668674,666626,664578,662530,660482]) (wL [658434,656386,654338,652290,650242,648194,646146,644098,642050,640002,637954,635906,633858,631810])) (wB (wL [629762,627714,625666,623618,621570,619522,617474,615426,613378,611330,609282,607234,605186]) (wL [603138,601090,599042,596994,594946,592898,590850,588802,586754,584706,582658,580610,578562,576514])))) (wB (wB (wB (wL [574466,572418,570370,568322,566274,564226,562178,560130,558082,556034,553986,551938,549890]) (wL [547842,545794,543746,541698,539650,537602,535554,533506,531458,529410,527362,525314,523266,521218])) (wB (wL [519170,517122,515074,513026,510978,508930,506882,504834,502786,500738,498690,496642,494594]) (wL [492546,490498,488450,486402,484354,482306,480258,478210,476162,474114,472066,470018,467970,465922]))) (wB (wB (wL [463874,461826,459778,457730,455682,453634,451586,449538,447490,445442,443394,441346,439298]) (wL [437250,435202,433154,431106,429058,427010,424962,422914,420866,418818,416770,414722,412674,410626])) (wB (wL [408578,406530,404482,402434,400386,398338,396290,394242,392194,390146,388098,386050,384002]) (wL [381954,379906,377858,375810,373762,371714,369666,367618,365570,363522,361474,359426,357378,355330])))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c20_sw : WitRunTree := (wB (wL [792578,790530,788482,786434,784386,783392,717856,652320]) (wL [586784,521248,455712,390176,324640,259104,193568,128032,62495]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_c20 : CoarseCellCertDP := ⟨30720, 30848, 16, 32, 172, 604, 1131, 934, 308, 473, 9446670, ⟨33008595001,6637⟩, ⟨13210165006,(-6677)⟩, ⟨40581626901,(-6673)⟩, 2611438, 2, 1, cc5_c20_fw, cc5_c20_sw, 5584416048, 2094855501, 3761923158, (⟨87008310360,6619⟩, ⟨13282688660,6624⟩), (⟨63963336446,3308⟩, ⟨97646429419,3312⟩), (⟨68572619776,(-7)⟩, ⟨10468296136,(-2)⟩), [⟨4, ⟨92578815644,(-11)⟩, ⟨79971939498,1397⟩, ⟨61161461085,(-11)⟩, ⟨13198127392,3040⟩, 160⟩, ⟨2, ⟨92578815644,(-11)⟩, ⟨79971939498,1397⟩, ⟨61161461085,(-11)⟩, ⟨13198127392,3040⟩, 161⟩, ⟨4, ⟨49459534784,(-11)⟩, ⟨74186638703,1787⟩, ⟨48117787969,(-11)⟩, ⟨58542756141,2634⟩, 162⟩, ⟨2, ⟨49459534784,(-11)⟩, ⟨74186638703,1787⟩, ⟨48117787969,(-11)⟩, ⟨58542756141,2634⟩, 163⟩, ⟨4, ⟨39290133100,(-11)⟩, ⟨90095906384,2087⟩, ⟨39358264457,(-11)⟩, ⟨36339472656,2439⟩, 164⟩, ⟨2, ⟨39290133100,(-11)⟩, ⟨90095906384,2087⟩, ⟨39358264457,(-11)⟩, ⟨36339472656,2439⟩, 165⟩, ⟨6, ⟨30280588915,(-11)⟩, ⟨22611743627,2289⟩, ⟨30280588915,(-11)⟩, ⟨22611743627,2289⟩, 166⟩, ⟨2, ⟨30280588915,(-11)⟩, ⟨22611743627,2289⟩, ⟨30280588915,(-11)⟩, ⟨22611743627,2289⟩, 167⟩], 1, 32246396⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_c20_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc5_envTab cc5_c20 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p06_l0 : List CoarseCellCertDP := [cc5_c18]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p06_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 29952 30400 cc5_p06_l0 = true := checkCoarseListDP_singleton rfl rfl cc5_c18_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p06_s1 : List CoarseCellCertDP := [cc5_c19]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p06_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 30400 30720 cc5_p06_s1 = true := checkCoarseListDP_singleton rfl rfl cc5_c19_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p06_l1 : List CoarseCellCertDP := cc5_p06_l0 ++ cc5_p06_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p06_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 29952 30720 cc5_p06_l1 = true := checkCoarseListDP_append cc5_p06_l0_ok cc5_p06_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p06_s2 : List CoarseCellCertDP := [cc5_c20]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p06_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 30720 30848 cc5_p06_s2 = true := checkCoarseListDP_singleton rfl rfl cc5_c20_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc5_p06_l2 : List CoarseCellCertDP := cc5_p06_l1 ++ cc5_p06_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc5_p06_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 29952 30848 cc5_p06_l2 = true := checkCoarseListDP_append cc5_p06_l1_ok cc5_p06_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc5_p06_cells : List CoarseCellCertDP := cc5_p06_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc5_p06_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 29952 30848 cc5_p06_cells = true := cc5_p06_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

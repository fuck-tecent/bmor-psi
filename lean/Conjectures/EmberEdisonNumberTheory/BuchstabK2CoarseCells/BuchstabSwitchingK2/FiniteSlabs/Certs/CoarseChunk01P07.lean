import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P07 (9cd39507d69a9b9029674950f834f6fdfc7be926).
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
def cc1_c21_fw : WitRunTree := (wL [1578016,1512480,1446944,1381408,1315872,1250335,1184800,1119264,1053728,988192,922656,857120,791584,726029])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c21_sw : WitRunTree := (wL [1273376,1142304,1011232,880160,749088,618016,486944,355872,224800,93700,74754,69137])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c21 : CoarseCellCertDP := ⟨7484, 7608, 4, 4, 168, 596, 959, 911, 300, 939, 24273245, ⟨50451865680,1602⟩, ⟨14211452038,(-1632)⟩, ⟨10635850706,(-1628)⟩, 10433746, 2, 1, cc1_c21_fw, cc1_c21_sw, 5600000390, 1998060548, 3913618185, (⟨32946081309,1579⟩, ⟨12058265760,1583⟩), (⟨98237464740,787⟩, ⟨35954912095,791⟩), (⟨17114935349,(-7)⟩, ⟨62640663378,(-4)⟩), [⟨4, ⟨93021403204,(-11)⟩, ⟨30852838303,336⟩, ⟨61220785278,(-11)⟩, ⟨50480551628,742⟩, 168⟩, ⟨2, ⟨93021403204,(-11)⟩, ⟨30852838303,336⟩, ⟨61220785278,(-11)⟩, ⟨50480551628,742⟩, 169⟩, ⟨4, ⟨49591592998,(-11)⟩, ⟨74593363097,432⟩, ⟨48140509553,(-11)⟩, ⟨16772400394,642⟩, 170⟩, ⟨2, ⟨49591592998,(-11)⟩, ⟨74593363097,432⟩, ⟨48140509553,(-11)⟩, ⟨16772400394,642⟩, 171⟩, ⟨4, ⟨39375872842,(-11)⟩, ⟨13296508782,507⟩, ⟨39347398441,(-11)⟩, ⟨64374017754,593⟩, 172⟩, ⟨2, ⟨39375872842,(-11)⟩, ⟨13296508782,507⟩, ⟨39347398441,(-11)⟩, ⟨64374017754,593⟩, 173⟩, ⟨6, ⟨30221954735,(-11)⟩, ⟨32999662046,556⟩, ⟨30221954735,(-11)⟩, ⟨32999662046,556⟩, 174⟩, ⟨2, ⟨30221954735,(-11)⟩, ⟨32999662046,556⟩, ⟨30221954735,(-11)⟩, ⟨32999662046,556⟩, 175⟩], 1, 10700998⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c21_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c21 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c22_fw : WitRunTree := (wB (wB (wL [1600544,1535008,1469472,1403936,1338400,1272864,1207328,1141792,1076256]) (wL [1010720,945180,884738,884226,879618,872450,871938,867330,860162])) (wB (wL [859650,855042,847874,847362,842754,835586,835074,830466,823298]) (wL [822786,818178,811010,810498,805890,798722,798210,793602,787488])))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c22_sw : WitRunTree := (wL [1256992,1125920,994848,863776,732704,601632,470560,339488,208416,77331])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c22 : CoarseCellCertDP := ⟨7608, 7680, 4, 4, 172, 600, 959, 926, 308, 954, 25776542, ⟨60683325761,1628⟩, ⟨17242485039,(-1659)⟩, ⟨13118082618,(-1655)⟩, 10191098, 2, 1, cc1_c22_fw, cc1_c22_sw, 5584415989, 2123459590, 3823834330, (⟨37624668320,1605⟩, ⟨13996376616,1609⟩), (⟨10778076653,801⟩, ⟨40094445150,804⟩), (⟨17571341845,(-7)⟩, ⟨65365391664,(-4)⟩), [⟨4, ⟨92289750721,(-11)⟩, ⟨91247624027,339⟩, ⟨61331139277,(-11)⟩, ⟨60817557558,748⟩, 176⟩, ⟨2, ⟨92289750721,(-11)⟩, ⟨91247624027,339⟩, ⟨61331139277,(-11)⟩, ⟨60817557558,748⟩, 177⟩, ⟨4, ⟨49372754603,(-11)⟩, ⟨22137844995,436⟩, ⟨48408078128,(-11)⟩, ⟨20282670062,648⟩, 178⟩, ⟨2, ⟨49372754603,(-11)⟩, ⟨22137844995,436⟩, ⟨48408078128,(-11)⟩, ⟨20282670062,648⟩, 179⟩, ⟨4, ⟨39233720650,(-11)⟩, ⟨39493241560,510⟩, ⟨39767182463,(-11)⟩, ⟨78242399545,599⟩, 180⟩, ⟨2, ⟨39233720650,(-11)⟩, ⟨39493241560,510⟩, ⟨39767182463,(-11)⟩, ⟨78242399545,599⟩, 181⟩, ⟨6, ⟨30872377687,(-11)⟩, ⟨40539628706,562⟩, ⟨30872377687,(-11)⟩, ⟨40539628706,562⟩, 182⟩, ⟨2, ⟨30872377687,(-11)⟩, ⟨40539628706,562⟩, ⟨30872377687,(-11)⟩, ⟨40539628706,562⟩, 183⟩], 1, 145801475⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c22_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c22 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c23_fw : WitRunTree := (wB (wB (wB (wB (wL [807938,805890,803842,801794,799746,797698,795650,793602,791554,789506,787458,785410,783362]) (wL [781314,779266,777218,775170,773122,771074,769026,766978,764930,762882,760834,758786,756738,754690])) (wB (wL [752642,750594,748546,746498,744450,742402,740354,738306,736258,734210,732162,730114,728066]) (wL [726018,723970,721922,719874,717826,715778,713730,711682,709634,707586,705538,703490,701442,699394]))) (wB (wB (wL [697346,695298,693250,691202,689154,687106,685058,683010,680962,678914,676866,674818,672770]) (wL [670722,668674,666626,664578,662530,660482,658434,656386,654338,652290,650242,648194,646146,644098])) (wB (wL [642050,640002,637954,635906,633858,631810,629762,627714,625666,623618,621570,619522,617474]) (wL [615426,613378,611330,609282,607234,605186,603138,601090,599042,596995,592898,590850,588802,586754])))) (wB (wB (wB (wL [584706,582658,580610,578562,576514,574466,572418,570370,568322,566274,564226,562178,560130]) (wL [558082,556034,553986,551938,549890,547842,545794,543746,541698,539650,537602,535554,533506,531458])) (wB (wL [529410,527362,525314,523266,521218,519170,517122,515074,513026,510978,508930,506882,504834]) (wL [502786,500738,498690,496642,494594,492546,490498,488450,486402,484354,482306,480258,478210,476162]))) (wB (wB (wL [474114,472066,470018,467970,465922,463874,461826,459778,457730,455682,453634,451586,449538]) (wL [447490,445442,443394,441346,439298,437250,435202,433154,431106,429058,427010,424962,422914,420866])) (wB (wL [418818,416770,414722,412674,410626,408578,406530,404482,402434,400386,398338,396290,394242,392194]) (wL [390146,388098,386050,384002,381954,379906,377858,375810,373763,368642,366594,365570,362498,360450])))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c23_sw : WitRunTree := (wB (wL [805890,803872,738336,672800,607264,541728,476192,410656]) (wL [345120,279584,214048,148512,82959,49154,48135,30722,29711]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_c23 : CoarseCellCertDP := ⟨7680, 7752, 4, 8, 172, 608, 1134, 934, 308, 480, 12126815, ⟨17051700369,1644⟩, ⟨38962579070,(-1675)⟩, ⟨29923260726,(-1671)⟩, 10460966, 2, 1, cc1_c23_fw, cc1_c23_sw, 5584416048, 2123213486, 3823074049, (⟨84100412079,1642⟩, ⟨32008616838,1646⟩), (⟨49642295694,819⟩, ⟨18893857742,823⟩), (⟨17117991060,(-7)⟩, ⟨65151073975,(-4)⟩), [⟨4, ⟨92865451429,(-11)⟩, ⟨51907078939,343⟩, ⟨61086042694,(-11)⟩, ⟨39773206799,756⟩, 184⟩, ⟨2, ⟨92865451429,(-11)⟩, ⟨51907078939,343⟩, ⟨61086042694,(-11)⟩, ⟨39773206799,756⟩, 185⟩, ⟨4, ⟨49545172268,(-11)⟩, ⟨80467164027,441⟩, ⟨47965306473,(-11)⟩, ⟨17550238446,654⟩, 186⟩, ⟨2, ⟨49545172268,(-11)⟩, ⟨80467164027,441⟩, ⟨47965306473,(-11)⟩, ⟨17550238446,654⟩, 187⟩, ⟨4, ⟨39345748462,(-11)⟩, ⟨35194338576,517⟩, ⟨39130101968,(-11)⟩, ⟨83993235052,604⟩, 188⟩, ⟨2, ⟨39345748462,(-11)⟩, ⟨35194338576,517⟩, ⟨39130101968,(-11)⟩, ⟨83993235052,604⟩, 189⟩, ⟨6, ⟨29935321579,(-11)⟩, ⟨86584157417,566⟩, ⟨29935321579,(-11)⟩, ⟨86584157417,566⟩, 190⟩, ⟨2, ⟨29935321579,(-11)⟩, ⟨86584157417,566⟩, ⟨29935321579,(-11)⟩, ⟨86584157417,566⟩, 191⟩], 1, 10088549⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_c23_ok : checkCoarseCellDP coarseSharedGrids coarseDpTrajs cc1_envTab cc1_c23 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p07_l0 : List CoarseCellCertDP := [cc1_c21]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p07_l0_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7484 7608 cc1_p07_l0 = true := checkCoarseListDP_singleton rfl rfl cc1_c21_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p07_s1 : List CoarseCellCertDP := [cc1_c22]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p07_s1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7608 7680 cc1_p07_s1 = true := checkCoarseListDP_singleton rfl rfl cc1_c22_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p07_l1 : List CoarseCellCertDP := cc1_p07_l0 ++ cc1_p07_s1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p07_l1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7484 7680 cc1_p07_l1 = true := checkCoarseListDP_append cc1_p07_l0_ok cc1_p07_s1_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p07_s2 : List CoarseCellCertDP := [cc1_c23]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p07_s2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7680 7752 cc1_p07_s2 = true := checkCoarseListDP_singleton rfl rfl cc1_c23_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private def cc1_p07_l2 : List CoarseCellCertDP := cc1_p07_l1 ++ cc1_p07_s2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cc1_p07_l2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7484 7752 cc1_p07_l2 = true := checkCoarseListDP_append cc1_p07_l1_ok cc1_p07_s2_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
def cc1_p07_cells : List CoarseCellCertDP := cc1_p07_l2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc1_p07_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 7484 7752 cc1_p07_cells = true := cc1_p07_l2_ok

end BuchstabSwitchingK2.FiniteSlabs

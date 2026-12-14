import Conjectures.Tfc.Tf076.CertChecker

namespace Tf076CertPart11
open Tf076CertChecker

def box30 : Box := ⟨2416, 2442, 13, 7300, 7350, 15, 4600, 4640, 15⟩
set_option maxRecDepth 20000 in
def tree30 : KDTree := (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.leaf (LeafCert.schur 22 [1489887,834708,353715,71947,-41903,-55746,-30449,-4127,8800,9391,4419,-297,-2312,-1963,-688,323,640,435,85,-142,-178,-95,2,52,49,19,-8,-18,-13,-3,4,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.schur 24 [5958323,3341253,1414007,287600,-167870,-223095,-121760,-16411,35270,37580,17653,-1220,-9266,-7851,-2741,1301,2563,1740,336,-572,-713,-379,11,210,195,75,-31,-71,-51,-11,17,22,13,0,-7,-7,-3,1,3,2,0,-1,-1]))) (KDTree.leaf (LeafCert.schur 24 [5964206,3338960,1413497,287288,-168076,-223088,-121634,-16291,35318,37560,17608,-1253,-9274,-7839,-2726,1310,2563,1735,331,-574,-712,-378,13,210,194,75,-32,-71,-51,-11,17,22,13,0,-7,-7,-3,1,3,2,0,-1,-1]))) (KDTree.leaf (LeafCert.schur 24 [5964200,3338372,1417276,287554,-168307,-223488,-121921,-16369,35390,37672,17677,-1245,-9304,-7874,-2743,1313,2575,1745,334,-576,-716,-380,12,211,196,75,-32,-71,-52,-11,17,23,13,0,-7,-7,-3,1,3,2,0,-1,-1]))) (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 24 [5955125,3344227,1412559,287498,-167946,-223089,-121706,-16358,35292,37573,17634,-1234,-9270,-7846,-2735,1305,2563,1738,333,-573,-713,-379,12,210,195,75,-32,-71,-51,-11,17,22,13,0,-7,-7,-3,1,3,2,0,-1,-1])) (KDTree.leaf (LeafCert.schur 24 [5957760,3343686,1412090,287295,-168114,-223114,-121634,-16275,35334,37567,17606,-1259,-9278,-7841,-2725,1312,2564,1735,330,-575,-712,-377,13,210,194,75,-32,-71,-51,-11,17,22,13,0,-7,-7,-3,1,3,2,0,-1,-1]))) (KDTree.leaf (LeafCert.schur 24 [5957757,3343392,1413980,287428,-168229,-223313,-121777,-16313,35370,37623,17641,-1255,-9294,-7858,-2733,1313,2570,1740,332,-576,-715,-379,13,211,195,75,-32,-71,-51,-11,17,23,13,0,-7,-7,-3,1,3,2,0,-1,-1]))) (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 22 [1488475,836662,352926,71828,-42051,-55800,-30417,-4066,8841,9397,4403,-316,-2322,-1962,-681,329,642,434,82,-144,-178,-94,3,53,49,19,-8,-18,-13,-3,4,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.schur 22 [1489134,836527,352809,71777,-42093,-55806,-30399,-4045,8851,9396,4396,-323,-2324,-1960,-679,330,642,433,82,-144,-178,-94,4,53,49,19,-8,-18,-13,-3,4,6,3,0,-2,-2,-1]))) (KDTree.leaf (LeafCert.schur 24 [5956533,3345814,1413125,287240,-168489,-223426,-121740,-16218,35441,37640,17618,-1286,-9311,-7858,-2723,1323,2574,1739,328,-579,-715,-378,14,212,195,75,-32,-71,-51,-11,17,23,13,0,-7,-7,-3,1,3,2,0,-1,-1])))) (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 22 [1490099,835786,352905,71773,-42070,-55785,-30390,-4048,8844,9390,4394,-321,-2322,-1959,-679,330,641,433,82,-144,-178,-94,3,53,49,19,-8,-18,-13,-3,4,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.schur 22 [1490758,835651,352788,71722,-42112,-55791,-30372,-4027,8854,9389,4387,-327,-2324,-1957,-676,331,642,432,81,-145,-178,-94,4,53,48,18,-8,-18,-13,-3,4,6,3,0,-2,-2,-1]))) (KDTree.leaf (LeafCert.schur 22 [1490757,835577,353261,71756,-42141,-55841,-30408,-4036,8863,9403,4396,-326,-2328,-1962,-678,332,643,434,81,-145,-179,-94,4,53,49,19,-8,-18,-13,-3,4,6,3,0,-2,-2,-1]))) (KDTree.split 2 (KDTree.leaf (LeafCert.schur 24 [5960489,3345295,1410533,286802,-168626,-223262,-121487,-16053,35467,37576,17541,-1327,-9309,-7833,-2700,1332,2570,1729,321,-580,-713,-375,16,212,194,73,-33,-71,-51,-11,17,22,12,0,-7,-7,-3,1,3,2,0,-1,-1])) (KDTree.leaf (LeafCert.schur 22 [1490451,836183,353047,71709,-42206,-55869,-30399,-4013,8881,9407,4390,-334,-2332,-1962,-676,334,644,433,80,-146,-179,-94,4,53,49,18,-8,-18,-13,-3,4,6,3,0,-2,-2,-1]))))) (KDTree.split 0 (KDTree.leaf (LeafCert.schur 24 [5959117,3343756,1416035,287381,-168659,-223688,-121919,-16261,35491,37711,17660,-1283,-9332,-7879,-2733,1325,2582,1745,330,-580,-718,-380,14,213,196,75,-33,-72,-51,-11,17,23,13,0,-7,-7,-3,1,3,2,0,-1,-1])) (KDTree.leaf (LeafCert.schur 24 [5964387,3342673,1415098,286975,-168995,-223737,-121774,-16093,35574,37699,17603,-1332,-9348,-7868,-2713,1339,2584,1739,323,-584,-718,-377,16,213,196,74,-33,-72,-51,-11,17,23,13,0,-7,-7,-3,1,3,2,0,-1,-1]))))) (KDTree.split 1 (KDTree.leaf (LeafCert.schur 24 [5973426,3336772,1413746,286711,-168780,-223374,-121524,-16037,35499,37596,17543,-1335,-9318,-7837,-2699,1335,2573,1730,320,-581,-714,-375,16,212,194,73,-33,-71,-51,-11,17,22,12,0,-7,-7,-3,1,3,2,0,-1,-1])) (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 24 [5967029,3342719,1410850,286506,-168932,-223361,-121414,-15932,35543,37582,17506,-1365,-9326,-7828,-2686,1343,2573,1726,316,-583,-713,-373,17,213,194,73,-33,-71,-51,-10,17,22,12,0,-7,-7,-3,1,3,2,0,-1,-1])) (KDTree.leaf (LeafCert.schur 22 [1493075,835409,352478,71525,-42317,-55852,-30317,-3941,8906,9393,4362,-353,-2336,-1954,-666,339,644,430,77,-147,-178,-93,5,53,48,18,-9,-18,-13,-3,4,6,3,0,-2,-2,-1]))) (KDTree.leaf (LeafCert.schur 22 [1493073,835262,353423,71591,-42375,-55952,-30389,-3960,8925,9421,4380,-352,-2343,-1963,-671,340,647,433,78,-147,-179,-93,5,54,49,18,-9,-18,-13,-3,4,6,3,0,-2,-2,-1]))))) (KDTree.split 0 (KDTree.split 1 (KDTree.leaf (LeafCert.schur 22 [1492036,834169,355560,71912,-42227,-56031,-30560,-4090,8890,9458,4435,-318,-2341,-1979,-688,332,649,439,84,-146,-181,-96,3,53,49,19,-8,-18,-13,-3,4,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.schur 24 [5965693,3341517,1420530,287270,-169426,-224348,-122167,-16167,35705,37864,17693,-1333,-9398,-7916,-2733,1347,2602,1753,326,-588,-724,-381,16,215,198,75,-34,-72,-52,-11,18,23,13,0,-7,-7,-3,1,3,2,0,-1,-1]))) (KDTree.leaf (LeafCert.schur 22 [1494364,834232,354877,71662,-42460,-56083,-30478,-3982,8950,9456,4401,-350,-2353,-1973,-675,341,651,436,79,-148,-181,-94,5,54,49,18,-9,-18,-13,-3,4,6,3,0,-2,-2,-1])))) (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.leaf (LeafCert.schur 24 [5954652,3348517,1411443,287037,-168649,-223432,-121649,-16124,35484,37630,17585,-1313,-9319,-7851,-2712,1330,2575,1735,324,-580,-715,-377,15,212,195,74,-33,-71,-51,-11,17,23,13,0,-7,-7,-3,1,3,2,0,-1,-1])) (KDTree.leaf (LeafCert.schur 22 [1488357,837735,352647,71712,-42227,-55886,-30403,-4007,8889,9412,4390,-336,-2334,-1963,-675,335,645,433,80,-146,-179,-94,4,53,49,18,-8,-18,-13,-3,4,6,3,0,-2,-2,-1]))) (KDTree.leaf (LeafCert.schur 24 [5959310,3348644,1410078,286536,-169115,-223536,-121484,-15908,35602,37627,17516,-1378,-9345,-7840,-2686,1349,2579,1729,315,-585,-715,-374,18,213,194,73,-34,-71,-51,-10,17,23,12,0,-7,-7,-3,1,3,2,0,-1,-1]))) (KDTree.split 0 (KDTree.leaf (LeafCert.schur 24 [5956668,3348597,1414325,287005,-169178,-223912,-121844,-16069,35634,37744,17614,-1346,-9367,-7879,-2713,1345,2590,1742,322,-586,-719,-378,16,214,196,74,-33,-72,-51,-11,17,23,13,0,-7,-7,-3,1,3,2,0,-1,-1])) (KDTree.leaf (LeafCert.schur 22 [1490484,836878,353347,71650,-42379,-55990,-30424,-3975,8929,9433,4389,-349,-2346,-1967,-673,340,648,434,79,-147,-180,-94,5,54,49,18,-9,-18,-13,-3,4,6,3,0,-2,-2,-1])))) (KDTree.split 2 (KDTree.leaf (LeafCert.schur 22 [1488557,838507,352209,71591,-42367,-55934,-30370,-3950,8926,9416,4375,-354,-2343,-1961,-669,340,647,432,78,-147,-179,-93,5,54,49,18,-9,-18,-13,-3,4,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.moment 8 (2) (2) (1))))) (KDTree.split 1 (KDTree.split 2 (KDTree.leaf (LeafCert.schur 24 [5967215,3347016,1408673,285925,-169619,-223608,-121265,-15657,35726,37609,17431,-1452,-9369,-7823,-2656,1370,2582,1720,305,-591,-714,-370,21,214,194,71,-35,-72,-50,-10,18,23,12,0,-7,-7,-3,1,3,2,0,-1,-1])) (KDTree.leaf (LeafCert.moment 8 (2) (2) (1)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (2))))) (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 22 [1489824,836866,354409,71766,-42395,-56084,-30514,-4016,8937,9462,4414,-341,-2352,-1977,-680,339,651,437,81,-148,-181,-95,4,54,49,19,-8,-18,-13,-3,4,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.moment 8 (2) (2) (1)))) (KDTree.leaf (LeafCert.moment 8 (2) (2) (1)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (2)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (2)))))) (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 22 [1495686,834255,352754,71427,-42428,-55895,-30299,-3901,8934,9397,4352,-366,-2342,-1954,-662,343,645,429,76,-148,-178,-92,5,54,48,18,-9,-18,-13,-2,4,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.moment 8 (5) (3) (2)))) (KDTree.leaf (LeafCert.moment 8 (5) (3) (2)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (2)))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok30 : checkTree box30 tree30 = true := by decide +kernel

def box31 : Box := ⟨2416, 2442, 13, 7350, 7400, 15, 2280, 2320, 14⟩
set_option maxRecDepth 20000 in
def tree31 : KDTree := (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 22 [1486701,841965,348838,71212,-42527,-55820,-30152,-3792,8963,9367,4306,-394,-2345,-1940,-648,350,644,424,71,-149,-177,-90,7,54,48,17,-9,-18,-12,-2,5,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.moment 8 (5) (5) (2)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (2))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok31 : checkTree box31 tree31 = true := by decide +kernel

def box32 : Box := ⟨2442, 2468, 13, 3650, 3700, 14, 2280, 2320, 14⟩
set_option maxRecDepth 20000 in
def tree32 : KDTree := (KDTree.split 1 (KDTree.split 2 (KDTree.leaf (LeafCert.schur 22 [1502326,834402,348208,70562,-42846,-55713,-29861,-3565,9026,9304,4210,-454,-2349,-1912,-617,364,640,413,62,-152,-175,-86,9,54,46,16,-10,-18,-12,-2,5,5,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.moment 8 (5) (5) (2)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (3))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok32 : checkTree box32 tree32 = true := by decide +kernel

def box33 : Box := ⟨1234, 1260, 12, 1800, 1850, 13, 1120, 1160, 13⟩
set_option maxRecDepth 20000 in
def tree33 : KDTree := (KDTree.split 1 (KDTree.leaf (LeafCert.schur 22 [1520498,824431,346314,69855,-42873,-55303,-29428,-3356,8999,9165,4088,-496,-2324,-1864,-584,370,627,397,54,-151,-169,-81,11,53,44,14,-10,-17,-11,-1,5,5,2,0,-2,-1])) (KDTree.split 2 (KDTree.leaf (LeafCert.schur 20 [378244,208799,84899,17249,-10878,-13827,-7263,-745,2290,2279,988,-150,-588,-458,-134,99,157,96,10,-39,-42,-19,4,13,11,3,-3,-4,-3,0,1])) (KDTree.leaf (LeafCert.moment 8 (5) (5) (3)))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok33 : checkTree box33 tree33 = true := by decide +kernel

def box34 : Box := ⟨604, 630, 11, 1800, 1850, 13, 1160, 1200, 13⟩
set_option maxRecDepth 20000 in
def tree34 : KDTree := (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 22 [1502026,826494,360916,72105,-42396,-56345,-30803,-4171,8935,9544,4495,-305,-2361,-2006,-703,332,657,448,87,-147,-184,-98,3,54,51,20,-8,-18,-13,-3,4,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.schur 22 [1512559,824326,359037,71296,-43068,-56442,-30510,-3835,9102,9521,4380,-404,-2394,-1983,-662,360,661,436,73,-154,-183,-93,7,56,50,18,-9,-19,-13,-2,5]))) (KDTree.leaf (LeafCert.moment 8 (5) (2) (3)))) (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.leaf (LeafCert.schur 22 [1495015,833652,357592,71807,-42676,-56389,-30674,-4018,9015,9538,4446,-351,-2378,-1998,-685,345,660,443,81,-150,-184,-96,5,55,50,19,-9,-19,-13,-3,5,6,3,0,-2,-2,-1])) (KDTree.leaf (LeafCert.moment 8 (5) (5) (3)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (3)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (3)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (3)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (3)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (4))))) (KDTree.leaf (LeafCert.moment 8 (5) (4) (3))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok34 : checkTree box34 tree34 = true := by decide +kernel

def box35 : Box := ⟨604, 630, 11, 1850, 1900, 13, 560, 600, 12⟩
set_option maxRecDepth 20000 in
def tree35 : KDTree := (KDTree.leaf (LeafCert.moment 8 (3) (5) (1)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok35 : checkTree box35 tree35 = true := by decide +kernel

def box36 : Box := ⟨630, 656, 11, 900, 950, 12, 560, 600, 12⟩
set_option maxRecDepth 20000 in
def tree36 : KDTree := (KDTree.leaf (LeafCert.moment 8 (5) (4) (2)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok36 : checkTree box36 tree36 = true := by decide +kernel

def box37 : Box := ⟨302, 328, 10, 900, 950, 12, 600, 640, 12⟩
set_option maxRecDepth 20000 in
def tree37 : KDTree := (KDTree.leaf (LeafCert.moment 8 (5) (5) (4)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok37 : checkTree box37 tree37 = true := by decide +kernel

def box38 : Box := ⟨302, 328, 10, 950, 1000, 12, 280, 320, 11⟩
set_option maxRecDepth 20000 in
def tree38 : KDTree := (KDTree.leaf (LeafCert.moment 8 (5) (5) (4)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok38 : checkTree box38 tree38 = true := by decide +kernel

def box39 : Box := ⟨56, 82, 8, 250, 300, 10, 40, 80, 9⟩
set_option maxRecDepth 20000 in
def tree39 : KDTree := (KDTree.leaf (LeafCert.moment 8 (2) (5) (0)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok39 : checkTree box39 tree39 = true := by decide +kernel

def box40 : Box := ⟨82, 108, 8, 100, 150, 9, 40, 80, 9⟩
set_option maxRecDepth 20000 in
def tree40 : KDTree := (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 18 [95167,49959,12676,3472,-1830,-2240,-1114,-111,306,287,118,-16,-60,-45,-13,8,12,7,1,-2,-3,-1])) (KDTree.leaf (LeafCert.schur 18 [100549,48798,11850,2952,-2144,-2257,-979,17,356,271,79,-42,-65,-36,-3,13,12]))) (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.leaf (LeafCert.schur 18 [97861,48156,15666,3830,-1941,-2516,-1310,-166,346,349,155,-11,-74,-59,-20,9,17,11,2,-3,-4,-2])) (KDTree.leaf (LeafCert.schur 20 [396997,190918,69492,15879,-8455,-10937,-5718,-699,1572,1585,703,-61,-354,-282,-91,47,84,53,9,-17,-20,-10,1,5,5,2,-1,-2,-1]))) (KDTree.leaf (LeafCert.schur 18 [97395,50390,15715,3709,-2280,-2729,-1338,-90,426,384,148,-35,-93,-64,-15,16,21,11,0,-5,-5,-2,1]))) (KDTree.leaf (LeafCert.schur 18 [103313,48012,15256,3313,-2473,-2696,-1207,12,454,359,110,-56,-93,-54,-5,20,19])))) (KDTree.split 2 (KDTree.leaf (LeafCert.schur 18 [95558,54242,10684,2798,-2495,-2426,-963,107,426,288,62,-65,-77,-36,4,18,13])) (KDTree.leaf (LeafCert.schur 18 [98270,53393,14057,3125,-2826,-2862,-1183,114,531,377,88,-85,-108,-52,4,27,21,5,-5,-7,-4,0,2])))) (KDTree.leaf (LeafCert.moment 8 (5) (4) (0)))) (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.leaf (LeafCert.schur 18 [100612,47265,19061,4081,-2296,-2952,-1545,-180,444,445,196,-21,-104,-82,-26,15,26,16,2,-6,-6,-3])) (KDTree.leaf (LeafCert.schur 18 [101952,46766,20733,4167,-2487,-3168,-1657,-181,497,495,216,-28,-121,-95,-29,19,31,19,2,-7,-8,-4,1]))) (KDTree.split 2 (KDTree.leaf (LeafCert.schur 20 [397682,198737,72944,15516,-10206,-12217,-6024,-366,2019,1827,700,-186,-469,-325,-71,88,111,58,-2,-29,-26,-9,5,9,6,1,-2,-2,-1])) (KDTree.leaf (LeafCert.schur 20 [402975,196684,79589,15841,-10973,-13075,-6453,-352,2242,2024,769,-223,-539,-372,-78,107,133,68,-4,-37,-32,-11,6,11,7])))) (KDTree.leaf (LeafCert.moment 8 (5) (2) (1)))) (KDTree.leaf (LeafCert.moment 8 (5) (1) (3)))) (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.leaf (LeafCert.schur 20 [395475,207284,72924,14829,-11617,-13018,-6037,17,2369,1949,632,-313,-550,-333,-36,125,128,53,-15,-39,-28,-6,9,11,5])) (KDTree.leaf (LeafCert.moment 8 (5) (5) (2)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (2)))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (4))))) (KDTree.leaf (LeafCert.moment 8 (5) (4) (2))))) (KDTree.leaf (LeafCert.moment 8 (5) (5) (1))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok40 : checkTree box40 tree40 = true := by decide +kernel

def box41 : Box := ⟨28, 54, 7, 150, 200, 9, 0, 40, 8⟩
set_option maxRecDepth 20000 in
def tree41 : KDTree := (KDTree.leaf (LeafCert.moment 8 (1) (1) (0)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok41 : checkTree box41 tree41 = true := by decide +kernel

def box42 : Box := ⟨1, 27, 6, 50, 100, 8, 40, 80, 8⟩
set_option maxRecDepth 20000 in
def tree42 : KDTree := (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.moment 0 (0) (0) (0))) (KDTree.split 1 (KDTree.split 2 (KDTree.leaf (LeafCert.schur 20 [287372,216500,132803,23855,-6399,-14672,-11183,-4430,677,2697,2340,1018,-146,-670,-611,-277,40,192,179,83,-12,-60,-56,-26,4,20,19,9,-1])) (KDTree.leaf (LeafCert.moment 8 (4) (-4) (-5)))) (KDTree.leaf (LeafCert.moment 0 (0) (0) (0))))) (KDTree.leaf (LeafCert.moment 2 (0) (0) (0)))) (KDTree.leaf (LeafCert.moment 0 (0) (0) (0)))) (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.leaf (LeafCert.schur 20 [355392,195847,124404,21470,-9450,-15684,-10283,-2853,1815,2978,1967,449,-534,-747,-460,-67,176,211,118,4,-60,-64,-31,4,21,20,8,-3,-8])) (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.moment 3 (0) (0) (0))) (KDTree.split 1 (KDTree.leaf (LeafCert.schur 20 [353223,211101,110585,20033,-10837,-15853,-9507,-1936,2318,2965,1659,137,-678,-712,-338,40,214,188,70,-32,-69,-51,-13,16,23,14,1,-7,-7])) (KDTree.leaf (LeafCert.moment 3 (0) (0) (0))))) (KDTree.leaf (LeafCert.moment 8 (1) (1) (1))))) (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.leaf (LeafCert.schur 20 [381631,192441,111923,19722,-10643,-15403,-9163,-1829,2235,2820,1559,117,-640,-662,-309,41,198,170,61,-30,-63,-45,-11,14,20,12,1,-6,-6])) (KDTree.leaf (LeafCert.moment 8 (5) (2) (5)))) (KDTree.leaf (LeafCert.moment 8 (1) (1) (1)))) (KDTree.leaf (LeafCert.moment 8 (1) (1) (1))))) (KDTree.leaf (LeafCert.moment 8 (1) (1) (1)))) (KDTree.leaf (LeafCert.moment 8 (4) (5) (5)))) (KDTree.leaf (LeafCert.moment 8 (1) (1) (1)))) (KDTree.leaf (LeafCert.moment 4 (0) (0) (0)))) (KDTree.leaf (LeafCert.moment 4 (0) (0) (0)))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ok42 : checkTree box42 tree42 = true := by decide +kernel

end Tf076CertPart11

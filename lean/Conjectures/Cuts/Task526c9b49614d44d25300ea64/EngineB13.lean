import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB12

noncomputable section
namespace Ap2PowWalk
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowLogShort Ap2PowBoxes Ap2PowEdges Ap2PowNode
open Ap2PowDensity Ap2PowLong Ap2PowSharpLong Ap2PowEndpointRank Ap2PowShortInt
open Ap2PowCenter Ap2PowRegisters Ap2PowResolvedCoarse Ap2PowGrid Ap2PowWheelData
open Ap2PowTiles Ap2PowTilesChecked Ap2PowHistBank Ap2PowHistTile Ap2PowHistLanes
open Ap2PowGroupFFT Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowAtomTuples
open scoped ArithmeticFunction.Moebius

private def regC21 : List (ℕ × ℤ × ℕ) := [
  (22163, 1, 41968958), (22171, -1, 41970472), (22177, 1, 41971607), (22181, 1, 41972363), (22189, -1, 41973876), (22193, -1, 41974632), (22199, 1, 41975766), (22207, 1, 41977277),
  (22213, 1, 41978410), (22223, 1, 41980298), (22229, -1, 41981430), (22237, 1, 41982939), (22247, -1, 41984825), (22259, -1, 41987087), (22261, 1, 41987464), (22271, -1, 41989347),
  (22273, -1, 41989724), (22277, -1, 41990477), (22279, -1, 41990854), (22283, -1, 41991607), (22291, -1, 41993112), (22303, -1, 41995370), (22307, -1, 41996122), (22313, 1, 41997250),
  (22327, 1, 41999881), (22331, 1, 42000632), (22339, 1, 42002134), (22343, -1, 42002885), (22349, -1, 42004011), (22357, 1, 42005513), (22361, 1, 42006263), (22367, -1, 42007388),
  (22369, -1, 42007763), (22381, -1, 42010013), (22387, 1, 42011137), (22391, -1, 42011886), (22397, -1, 42013010), (22403, 1, 42014134), (22409, -1, 42015257), (22411, 1, 42015631),
  (22427, 1, 42018625), (22433, -1, 42019746), (22441, -1, 42021242), (22447, -1, 42022363), (22453, -1, 42023484), (22459, 1, 42024605), (22469, -1, 42026472), (22481, -1, 42028711),
  (22483, -1, 42029085), (22487, 1, 42029831), (22489, 1, 42030204), (22493, 1, 42030950), (22499, 1, 42032068), (22501, -1, 42032441), (22507, 1, 42033560), (22511, -1, 42034305),
  (22513, 1, 42034677), (22523, 1, 42036540), (22531, -1, 42038030), (22541, -1, 42039891), (22543, -1, 42040263), (22549, -1, 42041379), (22567, -1, 42044726), (22571, -1, 42045469),
  (22573, -1, 42045841), (22577, 1, 42046584), (22579, 1, 42046956), (22597, 1, 42050298), (22601, 1, 42051040), (22613, -1, 42053267), (22619, -1, 42054380), (22621, -1, 42054750),
  (22637, -1, 42057716), (22639, -1, 42058087), (22643, -1, 42058828), (22651, -1, 42060309), (22657, 1, 42061420), (22663, 1, 42062531), (22669, -1, 42063641), (22679, -1, 42065491),
  (22681, 1, 42065861), (22691, -1, 42067710), (22697, -1, 42068818), (22699, -1, 42069188), (22703, 1, 42069927), (22709, -1, 42071035), (22717, -1, 42072513), (22721, -1, 42073251),
  (22727, -1, 42074359), (22733, 1, 42075466), (22739, -1, 42076573), (22741, -1, 42076942), (22751, -1, 42078786), (22753, 1, 42079154), (22769, -1, 42082103), (22777, -1, 42083576),
  (22783, -1, 42084681), (22787, -1, 42085417), (22807, -1, 42089097), (22811, -1, 42089832), (22817, -1, 42090935), (22829, 1, 42093141), (22837, 1, 42094610), (22843, 1, 42095712),
  (22849, 1, 42096814), (22853, -1, 42097548), (22859, -1, 42098649), (22861, -1, 42099016), (22871, -1, 42100850), (22873, 1, 42101217), (22877, -1, 42101950), (22879, 1, 42102317),
  (22889, 1, 42104150), (22901, -1, 42106348), (22903, 1, 42106715), (22907, -1, 42107447), (22921, -1, 42110010), (22927, 1, 42111108), (22937, -1, 42112937), (22943, -1, 42114034),
  (22949, 1, 42115130), (22951, 1, 42115496), (22961, -1, 42117323), (22963, -1, 42117688), (22969, 1, 42118784), (22973, -1, 42119514), (22987, 1, 42122070), (22991, 1, 42122799),
  (22993, -1, 42123164), (22999, 1, 42124259), (23003, -1, 42124988), (23011, -1, 42126447), (23017, -1, 42127540), (23021, -1, 42128269), (23027, -1, 42129362), (23029, -1, 42129726),
  (23039, -1, 42131547), (23041, -1, 42131911), (23053, -1, 42134095), (23057, -1, 42134823), (23059, -1, 42135187), (23063, -1, 42135914), (23071, -1, 42137369), (23077, 1, 42138459),
  (23081, -1, 42139186), (23083, 1, 42139550), (23087, -1, 42140277), (23099, -1, 42142456), (23117, -1, 42145723), (23119, 1, 42146086), (23129, 1, 42147900), (23131, -1, 42148263),
  (23141, 1, 42150075), (23143, -1, 42150438), (23147, 1, 42151163), (23159, -1, 42153337), (23167, -1, 42154785), (23173, -1, 42155871), (23183, 1, 42157681), (23189, -1, 42158766)
]

private def regC22 : List (ℕ × ℤ × ℕ) := [
  (23197, -1, 42160213), (23201, -1, 42160936), (23203, -1, 42161298), (23209, -1, 42162382), (23213, 1, 42163105), (23227, -1, 42165634), (23249, 1, 42169605), (23251, -1, 42169966),
  (23263, 1, 42172130), (23267, 1, 42172851), (23269, -1, 42173212), (23279, -1, 42175014), (23291, -1, 42177175), (23293, -1, 42177535), (23297, -1, 42178256), (23311, -1, 42180775),
  (23321, -1, 42182574), (23323, 1, 42182934), (23327, -1, 42183653), (23329, 1, 42184013), (23333, -1, 42184732), (23339, -1, 42185810), (23347, 1, 42187248), (23357, -1, 42189044),
  (23363, 1, 42190121), (23369, -1, 42191198), (23371, -1, 42191557), (23377, 1, 42192634), (23381, 1, 42193351), (23383, 1, 42193710), (23393, 1, 42195504), (23399, -1, 42196579),
  (23407, 1, 42198013), (23411, 1, 42198730), (23417, -1, 42199804), (23423, 1, 42200879), (23431, -1, 42202311), (23447, -1, 42205174), (23449, 1, 42205532), (23453, 1, 42206248),
  (23459, -1, 42207320), (23473, -1, 42209823), (23479, 1, 42210895), (23489, 1, 42212681), (23497, -1, 42214109), (23501, 1, 42214823), (23509, -1, 42216251), (23521, 1, 42218391),
  (23531, -1, 42220174), (23533, 1, 42220530), (23537, -1, 42221243), (23539, -1, 42221600), (23549, -1, 42223381), (23557, -1, 42224806), (23561, -1, 42225518), (23563, -1, 42225874),
  (23567, -1, 42226586), (23581, -1, 42229077), (23587, 1, 42230144), (23593, -1, 42231211), (23599, -1, 42232277), (23603, -1, 42232988), (23609, -1, 42234054), (23623, -1, 42236541),
  (23627, -1, 42237251), (23629, -1, 42237606), (23633, -1, 42238316), (23641, 1, 42239735), (23651, 1, 42241509), (23657, 1, 42242573), (23659, 1, 42242928), (23663, -1, 42243637),
  (23669, -1, 42244700), (23671, -1, 42245054), (23677, -1, 42246117), (23687, -1, 42247888), (23689, -1, 42248243), (23701, 1, 42250367), (23707, 1, 42251428), (23711, 1, 42252136),
  (23717, 1, 42253197), (23719, -1, 42253551), (23729, 1, 42255319), (23741, -1, 42257439), (23743, -1, 42257793), (23747, -1, 42258499), (23753, -1, 42259559), (23761, -1, 42260971),
  (23767, -1, 42262030), (23773, -1, 42263089), (23789, -1, 42265911), (23791, 1, 42266264), (23797, 1, 42267321), (23801, -1, 42268026), (23813, -1, 42270140), (23819, -1, 42271197),
  (23827, -1, 42272606), (23831, -1, 42273310), (23833, -1, 42273662), (23843, 1, 42275421), (23857, -1, 42277883), (23861, 1, 42278586), (23869, -1, 42279992), (23873, -1, 42280695),
  (23879, -1, 42281749), (23887, -1, 42283154), (23893, -1, 42284208), (23899, -1, 42285261), (23909, -1, 42287015), (23911, -1, 42287366), (23917, -1, 42288419), (23923, 1, 42289471),
  (23927, 1, 42290172), (23929, -1, 42290522), (23939, 1, 42292275), (23941, 1, 42292625), (23951, 1, 42294377), (23957, -1, 42295427), (23971, -1, 42297878), (23977, -1, 42298928),
  (23981, -1, 42299627), (23993, -1, 42301725), (23999, 1, 42302774), (24001, -1, 42303124), (24007, -1, 42304172), (24019, -1, 42306268), (24023, -1, 42306967), (24029, -1, 42308014),
  (24043, -1, 42310457), (24047, 1, 42311155), (24049, -1, 42311504), (24053, 1, 42312201), (24061, -1, 42313596), (24067, 1, 42314642), (24071, -1, 42315339), (24077, -1, 42316384),
  (24083, -1, 42317429), (24091, -1, 42318822), (24097, -1, 42319867), (24103, -1, 42320911), (24107, -1, 42321607), (24109, -1, 42321955), (24113, -1, 42322651), (24119, 1, 42323694),
  (24121, -1, 42324042), (24131, 1, 42325781), (24133, -1, 42326128), (24137, -1, 42326823), (24139, 1, 42327171), (24151, -1, 42329255), (24161, 1, 42330992), (24163, 1, 42331339),
  (24169, -1, 42332380), (24179, -1, 42334115), (24181, -1, 42334462), (24197, -1, 42337237), (24203, -1, 42338277), (24209, 1, 42339316), (24217, 1, 42340702), (24221, 1, 42341395)
]

private def regC23 : List (ℕ × ℤ × ℕ) := [
  (24223, -1, 42341741), (24229, -1, 42342780), (24239, -1, 42344511), (24247, -1, 42345895), (24251, -1, 42346587), (24253, 1, 42346933), (24257, 1, 42347624), (24281, -1, 42351772),
  (24287, 1, 42352808), (24289, 1, 42353154), (24307, 1, 42356261), (24313, 1, 42357296), (24317, -1, 42357986), (24319, 1, 42358331), (24329, -1, 42360055), (24337, -1, 42361434),
  (24341, 1, 42362124), (24347, 1, 42363157), (24359, -1, 42365224), (24371, -1, 42367290), (24373, -1, 42367634), (24379, -1, 42368667), (24383, 1, 42369355), (24391, -1, 42370731),
  (24407, -1, 42373481), (24413, -1, 42374512), (24419, -1, 42375543), (24421, -1, 42375886), (24433, 1, 42377947), (24439, -1, 42378977), (24443, -1, 42379663), (24457, 1, 42382065),
  (24461, 1, 42382751), (24467, 1, 42383779), (24469, -1, 42384122), (24473, -1, 42384808), (24481, -1, 42386179), (24487, 1, 42387206), (24499, -1, 42389261), (24503, 1, 42389946),
  (24509, -1, 42390973), (24511, 1, 42391315), (24517, -1, 42392342), (24523, 1, 42393368), (24527, -1, 42394052), (24533, -1, 42395078), (24539, 1, 42396104), (24547, -1, 42397471),
  (24551, -1, 42398154), (24553, 1, 42398496), (24559, 1, 42399521), (24569, 1, 42401228), (24571, -1, 42401570), (24581, 1, 42403277), (24589, 1, 42404641), (24593, -1, 42405324),
  (24601, 1, 42406688), (24611, -1, 42408392), (24613, 1, 42408733), (24617, 1, 42409415), (24623, -1, 42410437), (24631, -1, 42411799), (24637, 1, 42412821), (24641, 1, 42413502),
  (24653, 1, 42415544), (24659, -1, 42416565), (24671, -1, 42418605), (24677, -1, 42419625), (24683, -1, 42420645), (24691, -1, 42422004), (24697, -1, 42423023), (24709, -1, 42425061),
  (24721, 1, 42427097), (24727, 1, 42428115), (24733, -1, 42429133), (24743, 1, 42430828), (24749, -1, 42431845), (24751, 1, 42432184), (24763, -1, 42434217), (24767, -1, 42434895),
  (24779, 1, 42436926), (24781, -1, 42437265), (24793, -1, 42439295), (24797, 1, 42439972), (24799, -1, 42440310), (24809, -1, 42442001), (24811, 1, 42442339), (24821, -1, 42444030),
  (24823, 1, 42444368), (24839, 1, 42447070), (24841, -1, 42447408), (24847, -1, 42448421), (24851, -1, 42449096), (24859, -1, 42450446), (24877, -1, 42453482), (24881, 1, 42454156),
  (24883, 1, 42454493), (24887, 1, 42455168), (24889, -1, 42455505), (24901, 1, 42457526), (24907, -1, 42458537), (24917, -1, 42460221), (24919, -1, 42460557), (24923, -1, 42461230),
  (24929, 1, 42462240), (24931, 1, 42462577), (24943, -1, 42464595), (24949, 1, 42465604), (24953, -1, 42466276), (24961, 1, 42467621), (24967, -1, 42468629), (24971, -1, 42469301),
  (24977, -1, 42470308), (24979, -1, 42470644), (24989, -1, 42472323), (24991, 1, 42472659), (25009, 1, 42475679), (25013, -1, 42476349), (25019, 1, 42477355), (25021, 1, 42477691),
  (25031, -1, 42479367), (25033, -1, 42479702), (25037, -1, 42480372), (25043, 1, 42481377), (25049, 1, 42482382), (25057, -1, 42483721), (25063, 1, 42484725), (25073, -1, 42486398),
  (25087, -1, 42488740), (25097, -1, 42490411), (25111, -1, 42492750), (25117, -1, 42493752), (25121, -1, 42494420), (25127, -1, 42495422), (25133, 1, 42496423), (25147, -1, 42498759),
  (25153, -1, 42499760), (25159, 1, 42500760), (25163, -1, 42501427), (25169, -1, 42502427), (25171, -1, 42502760), (25183, -1, 42504759), (25187, 1, 42505425), (25189, -1, 42505759),
  (25199, 1, 42507423), (25217, 1, 42510418), (25219, -1, 42510751), (25229, -1, 42512414), (25237, -1, 42513744), (25241, 1, 42514408), (25243, -1, 42514741), (25247, -1, 42515405),
  (25253, -1, 42516402), (25261, -1, 42517730), (25271, 1, 42519390), (25273, 1, 42519722), (25283, 1, 42521382), (25297, 1, 42523704), (25301, -1, 42524367), (25303, -1, 42524698)
]

private def regC24 : List (ℕ × ℤ × ℕ) := [
  (25307, -1, 42525361), (25309, -1, 42525693), (25321, -1, 42527681), (25331, 1, 42529337), (25339, -1, 42530661), (25343, -1, 42531324), (25349, -1, 42532316), (25351, 1, 42532647),
  (25357, -1, 42533640), (25367, -1, 42535294), (25373, -1, 42536286), (25379, 1, 42537277), (25387, 1, 42538599), (25391, -1, 42539260), (25393, 1, 42539590), (25397, 1, 42540251),
  (25409, -1, 42542232), (25411, -1, 42542563), (25423, -1, 42544543), (25427, 1, 42545203), (25429, 1, 42545533), (25439, -1, 42547182), (25447, -1, 42548500), (25453, -1, 42549489),
  (25457, -1, 42550148), (25463, -1, 42551137), (25469, -1, 42552125), (25471, -1, 42552454), (25477, 1, 42553442), (25481, 1, 42554101), (25489, 1, 42555417), (25499, 1, 42557063),
  (25511, 1, 42559036), (25523, -1, 42561008), (25537, -1, 42563309), (25541, -1, 42563965), (25547, 1, 42564951), (25559, 1, 42566920), (25561, -1, 42567249), (25567, 1, 42568233),
  (25573, 1, 42569217), (25577, -1, 42569873), (25579, -1, 42570201), (25583, -1, 42570857), (25589, -1, 42571841), (25591, 1, 42572168), (25601, -1, 42573807), (25603, -1, 42574135),
  (25609, -1, 42575117), (25621, -1, 42577082), (25633, -1, 42579046), (25639, -1, 42580028), (25643, -1, 42580682), (25651, 1, 42581991), (25657, -1, 42582972), (25661, 1, 42583626),
  (25667, -1, 42584606), (25673, -1, 42585586), (25679, -1, 42586567), (25681, 1, 42586893), (25693, -1, 42588853), (25703, -1, 42590485), (25709, 1, 42591464), (25717, -1, 42592769),
  (25733, -1, 42595377), (25741, -1, 42596681), (25747, -1, 42597659), (25757, 1, 42599287), (25759, -1, 42599613), (25763, -1, 42600264), (25769, 1, 42601241), (25771, -1, 42601567),
  (25777, 1, 42602543), (25787, 1, 42604170), (25793, -1, 42605146), (25799, -1, 42606121), (25801, -1, 42606446), (25807, 1, 42607422), (25811, 1, 42608072), (25813, 1, 42608397),
  (25819, -1, 42609372), (25841, -1, 42612944), (25843, 1, 42613269), (25847, -1, 42613918), (25849, -1, 42614242), (25853, 1, 42614891), (25867, -1, 42617162), (25871, 1, 42617810),
  (25873, -1, 42618135), (25877, 1, 42618783), (25889, -1, 42620728), (25901, 1, 42622671), (25903, -1, 42622995), (25913, -1, 42624614), (25919, -1, 42625585), (25931, -1, 42627527),
  (25933, -1, 42627850), (25937, 1, 42628497), (25939, -1, 42628820), (25943, -1, 42629467), (25951, -1, 42630760), (25957, 1, 42631730), (25969, -1, 42633669), (25979, 1, 42635283),
  (25981, -1, 42635606), (25997, -1, 42638188), (25999, -1, 42638511), (26003, -1, 42639156), (26017, -1, 42641414), (26021, -1, 42642059), (26023, 1, 42642381), (26029, -1, 42643348),
  (26041, -1, 42645281), (26051, 1, 42646892), (26053, -1, 42647214), (26057, 1, 42647858), (26063, 1, 42648823), (26069, 1, 42649789), (26077, 1, 42651076), (26083, -1, 42652041),
  (26093, 1, 42653648), (26099, -1, 42654613), (26101, 1, 42654934), (26107, -1, 42655898), (26111, -1, 42656541), (26113, -1, 42656862), (26119, -1, 42657826), (26123, 1, 42658468),
  (26137, 1, 42660715), (26141, -1, 42661357), (26149, 1, 42662640), (26153, -1, 42663282), (26161, -1, 42664565), (26167, 1, 42665527), (26171, -1, 42666168), (26177, -1, 42667129),
  (26179, 1, 42667450), (26183, -1, 42668090), (26189, -1, 42669052), (26203, -1, 42671293), (26207, 1, 42671933), (26209, -1, 42672253), (26219, 1, 42673853), (26227, -1, 42675133),
  (26233, 1, 42676092), (26237, -1, 42676732), (26249, -1, 42678650), (26251, -1, 42678969), (26261, -1, 42680567), (26263, -1, 42680886), (26267, -1, 42681525), (26269, 1, 42681844),
  (26281, 1, 42683760), (26287, 1, 42684717), (26291, 1, 42685356), (26293, -1, 42685675), (26297, -1, 42686313), (26309, -1, 42688226), (26311, 1, 42688545), (26317, -1, 42689501)
]

private def regC25 : List (ℕ × ℤ × ℕ) := [
  (26321, -1, 42690139), (26329, 1, 42691414), (26339, -1, 42693006), (26347, -1, 42694280), (26357, -1, 42695872), (26359, 1, 42696190), (26363, 1, 42696826), (26371, -1, 42698099),
  (26387, -1, 42700643), (26393, -1, 42701597), (26399, -1, 42702550), (26407, -1, 42703821), (26413, 1, 42704774), (26417, -1, 42705409), (26423, -1, 42706361), (26431, -1, 42707631),
  (26437, -1, 42708583), (26441, 1, 42709218), (26447, 1, 42710169), (26449, -1, 42710487), (26459, -1, 42712072), (26461, 1, 42712389), (26471, 1, 42713974), (26479, -1, 42715241),
  (26483, 1, 42715875), (26489, -1, 42716825), (26491, 1, 42717142), (26497, -1, 42718092), (26501, -1, 42718725), (26513, -1, 42720623), (26527, 1, 42722838), (26531, 1, 42723470),
  (26539, -1, 42724735), (26549, 1, 42726315), (26557, -1, 42727578), (26561, -1, 42728210), (26563, 1, 42728526), (26573, -1, 42730105), (26591, -1, 42732945), (26597, -1, 42733891),
  (26599, 1, 42734206), (26603, 1, 42734837), (26617, 1, 42737044), (26623, 1, 42737989), (26627, -1, 42738619), (26633, -1, 42739564), (26641, -1, 42740824), (26647, -1, 42741769),
  (26659, 1, 42743657), (26669, -1, 42745230), (26671, 1, 42745545), (26681, -1, 42747117), (26683, -1, 42747431), (26687, -1, 42748060), (26693, -1, 42749003), (26699, -1, 42749946),
  (26701, -1, 42750260), (26711, -1, 42751830), (26713, -1, 42752144), (26717, -1, 42752772), (26723, -1, 42753714), (26729, -1, 42754656), (26731, -1, 42754970), (26737, -1, 42755911),
  (26743, 1, 42756852), (26759, -1, 42759361), (26773, 1, 42761555), (26777, -1, 42762181), (26779, 1, 42762494), (26783, -1, 42763121), (26791, 1, 42764374), (26797, 1, 42765313),
  (26801, -1, 42765939), (26813, -1, 42767816), (26821, -1, 42769068), (26827, 1, 42770006), (26833, -1, 42770944), (26837, 1, 42771569), (26839, -1, 42771882), (26849, -1, 42773444),
  (26857, 1, 42774694), (26861, -1, 42775318), (26863, -1, 42775630), (26867, 1, 42776255), (26869, 1, 42776567), (26879, -1, 42778128), (26881, -1, 42778440), (26891, -1, 42780000),
  (26893, -1, 42780312), (26899, 1, 42781248), (26903, -1, 42781871), (26909, 1, 42782807), (26921, -1, 42784677), (26927, -1, 42785611), (26947, -1, 42788725), (26951, -1, 42789348),
  (26953, -1, 42789659), (26959, -1, 42790593), (26963, 1, 42791215), (26969, 1, 42792148), (26977, 1, 42793392), (26981, -1, 42794014), (26987, -1, 42794947), (26989, 1, 42795258),
  (26993, -1, 42795879), (27007, 1, 42798054), (27011, -1, 42798675), (27017, -1, 42799607), (27019, 1, 42799917), (27023, 1, 42800538), (27029, 1, 42801469), (27031, -1, 42801780),
  (27043, -1, 42803641), (27059, -1, 42806122), (27061, -1, 42806432), (27067, -1, 42807362), (27073, -1, 42808292), (27077, -1, 42808911), (27089, 1, 42810770), (27091, -1, 42811079),
  (27101, 1, 42812627), (27103, -1, 42812937), (27107, -1, 42813556), (27109, -1, 42813865), (27119, 1, 42815412), (27121, 1, 42815722), (27127, -1, 42816649), (27133, 1, 42817577),
  (27143, -1, 42819123), (27161, 1, 42821903), (27169, 1, 42823138), (27179, -1, 42824682), (27191, -1, 42826533), (27193, 1, 42826842), (27197, -1, 42827459), (27199, 1, 42827767)
]

def regTable : List (ℕ × ℤ × ℕ) := [regC0, regC1, regC2, regC3, regC4, regC5, regC6, regC7, regC8, regC9, regC10, regC11, regC12, regC13, regC14, regC15, regC16, regC17, regC18, regC19, regC20, regC21, regC22, regC23, regC24, regC25].flatten

def checkRegEntries : ℕ → ℕ → List (ℕ × ℤ × ℕ) → Bool
  | 0, _, xs => xs.isEmpty
  | n + 1, d, xs =>
    if moebWheel27200 d = 0 then checkRegEntries n (d + 1) xs
    else match xs with
      | [] => false
      | (d', m', j') :: rest =>
        decide (d' = d ∧ m' = moebWheel27200 d) &&
        (if d = 1 then decide (j' = 0)
         else decide (15144960 ≤ j' ∧ j' + 1 ≤ 84013567) &&
              decide (edgeFast j' ≤ d ∧ d < edgeFast (j' + 1))) &&
        checkRegEntries n (d + 1) rest

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem regTable_ok : checkRegEntries 27200 1 regTable = true := by decide +kernel

def stepRegList (target : ℕ) : Reg → List (ℕ × ℤ × ℕ) → Reg × List (ℕ × ℤ × ℕ)
  | r, [] => (r, [])
  | r, (d, m, j) :: rest =>
    if d ≤ target then stepRegList target (update r m j d) rest
    else (r, (d, m, j) :: rest)

private theorem head_ge_of_checkRegEntries :
    ∀ n d d' m' j' rest, checkRegEntries n d ((d', m', j') :: rest) = true → d ≤ d' := by
  intro n
  induction n with
  | zero => intro d d' m' j' rest h; simp [checkRegEntries] at h
  | succ n ih =>
    intro d d' m' j' rest h
    unfold checkRegEntries at h
    by_cases hm0 : moebWheel27200 d = 0
    · rw [if_pos hm0] at h
      exact Nat.le_of_succ_le (ih (d + 1) d' m' j' rest h)
    · rw [if_neg hm0] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.le_of_eq h.1.1.1.symm

private theorem stepRegList_spec :
    ∀ n d xs target, 1 ≤ d → d + n = 27201 → checkRegEntries n d xs = true →
      d - 1 ≤ target → target ≤ 27200 →
      let res := stepRegList target (record (d - 1)) xs
      res.1 = record target ∧
      checkRegEntries (27201 - (target + 1)) (target + 1) res.2 = true := by
  intro n
  induction n with
  | zero =>
    intro d xs target hd1 hdn hchk ht1 ht2
    have hd : d = 27201 := by omega
    have ht : target = 27200 := by omega
    subst hd; subst ht
    cases xs with
    | nil => dsimp only; rw [stepRegList]; exact ⟨rfl, hchk⟩
    | cons _ _ => simp [checkRegEntries] at hchk
  | succ n ih =>
    intro d xs target hd1 hdn hchk ht1 ht2
    by_cases hdone : target = d - 1
    · subst hdone
      rw [show d - 1 + 1 = d by omega, show 27201 - d = n + 1 by omega]
      cases xs with
      | nil => dsimp only; rw [stepRegList]; exact ⟨rfl, hchk⟩
      | cons hd rest =>
        rcases hd with ⟨d', m', j'⟩
        have hge := head_ge_of_checkRegEntries (n + 1) d d' m' j' rest hchk
        dsimp only
        rw [stepRegList, if_neg (by omega)]
        exact ⟨rfl, hchk⟩
    · have hdt : d ≤ target := by omega
      have hd_le27200 : d ≤ 27200 := by omega
      have hrec_eq : d - 1 + 1 = d := by omega
      unfold checkRegEntries at hchk
      by_cases hm0 : moebWheel27200 d = 0
      · rw [if_pos hm0] at hchk
        have hmo : moeb d = 0 := by rw [← moebWheel27200_eq d hd_le27200]; exact hm0
        have hrec_d : record d = record (d - 1) := by
          have h1 : record (d - 1 + 1) = update (record (d - 1)) (moeb (d - 1 + 1)) (logBinMax (d - 1 + 1)) (d - 1 + 1) := rfl
          rw [hrec_eq] at h1
          rw [h1, hmo, no_change]
        have hih := ih (d + 1) xs target (by omega) (by omega) hchk (by omega) ht2
        simpa only [Nat.add_sub_cancel, hrec_d] using hih
      · rw [if_neg hm0] at hchk
        cases xs with
        | nil => contradiction
        | cons hd rest =>
          rcases hd with ⟨d', m', j'⟩
          simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨hd_m, hlog⟩, hrest⟩
          have hdm := of_decide_eq_true hd_m
          rcases hdm with ⟨rfl, rfl⟩
          have hm_eq : moebWheel27200 d' = moeb d' := moebWheel27200_eq d' hd_le27200
          have hj_eq : j' = logBinMax d' := by
            split_ifs at hlog with hd1'
            · subst hd1'; simp [of_decide_eq_true hlog, logBinMax, logBin]
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlog
              rcases hlog with ⟨⟨hj_lo, hj_hi⟩, ⟨he_lo, he_hi⟩⟩
              rw [edgeFast_eq] at he_lo he_hi
              have hd_pos : 0 < d' := by omega
              have hb1 : 29580 ≤ j' / tileSize := (Nat.le_div_iff_mul_le (by decide)).mpr (by change 29580 * 512 ≤ j'; omega)
              have hb2 : j' / tileSize < 164089 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by change j' < 164089 * 512; omega)
              have hc1 : 29580 ≤ (j' + 1) / tileSize := (Nat.le_div_iff_mul_le (by decide)).mpr (by change 29580 * 512 ≤ j' + 1; omega)
              have hc2 : (j' + 1) / tileSize < 164089 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by change j' + 1 < 164089 * 512; omega)
              have hle_bin := (sieve_edge_le_index hb1 hb2 hd_pos).mp he_lo
              have hlt_bin : ¬ j' + 1 ≤ logBinMax d' := fun h => by
                have := (sieve_edge_le_index hc1 hc2 hd_pos).mpr h; omega
              omega
          have hrec_d : update (record (d' - 1)) (moebWheel27200 d') j' d' = record d' := by
            have h1 : record (d' - 1 + 1) = update (record (d' - 1)) (moeb (d' - 1 + 1)) (logBinMax (d' - 1 + 1)) (d' - 1 + 1) := rfl
            rw [hrec_eq] at h1
            rw [h1, hm_eq, hj_eq]
          simp only [stepRegList, hdt, ↓reduceIte, hrec_d]
          have hih := ih (d' + 1) rest target (by omega) (by omega) hrest (by omega) ht2
          simpa only [Nat.add_sub_cancel] using hih

structure WalkState where
  dCur : ℕ
  reg : Reg
  rest : List (ℕ × ℤ × ℕ)

def WalkInv (st : WalkState) : Prop :=
  st.dCur ≤ 27200 ∧ st.reg = record st.dCur ∧
  checkRegEntries (27201 - (st.dCur + 1)) (st.dCur + 1) st.rest = true

def initWalkState : WalkState := ⟨0, empty, regTable⟩

theorem initWalkState_inv : WalkInv initWalkState := by
  refine ⟨by decide, rfl, ?_⟩
  exact regTable_ok

def advanceReg (target : ℕ) (st : WalkState) : WalkState :=
  let res := stepRegList target st.reg st.rest
  ⟨target, res.1, res.2⟩

theorem advanceReg_inv {target : ℕ} {st : WalkState} (hinv : WalkInv st)
    (hlo : st.dCur ≤ target) (hhi : target ≤ 27200) : WalkInv (advanceReg target st) := by
  rcases hinv with ⟨hd, hreg, hchk⟩
  have hsp := stepRegList_spec (27201 - (st.dCur + 1)) (st.dCur + 1) st.rest target
    (by omega) (by omega) hchk (by omega) hhi
  simp only [Nat.add_sub_cancel, ← hreg] at hsp
  exact ⟨hhi, hsp.1, hsp.2⟩

theorem lane_and_mask {W lim idx x : ℕ} (hidx : idx < lim) :
    lane W idx (x &&& ((1 <<< (W * lim)) - 1)) = lane W idx x := by
  unfold lane
  have hmod : x &&& ((1 <<< (W * lim)) - 1) = x % (1 <<< (W * lim)) := mask_mod x (W * lim)
  rw [hmod, Nat.one_shiftLeft]
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < W
  · simp only [Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    have hlt : W * idx + b < W * lim := by
      calc W * idx + b < W * idx + W := Nat.add_lt_add_left hb _
        _ = W * (idx + 1) := by ring
        _ ≤ W * lim := Nat.mul_le_mul_left W hidx
    simp [hlt]
  · simp [Nat.testBit_mod_two_pow, hb]

theorem lane_shiftRight {W m1 idx x : ℕ} :
    lane W idx (x >>> (W * m1)) = lane W (m1 + idx) x := by
  unfold lane
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  congr 2; ring

theorem lane_add_mul_lt {W idx lo x m : ℕ} (hw : 0 < W) (hlo : lo < (2 ^ W) ^ idx)
    (hm : m < idx) : lane W m (lo + (x <<< (W * idx))) = lane W m lo := by
  unfold lane
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_mul]
  have hk : idx = m + (idx - m) := by omega
  have hkm : 1 ≤ idx - m := by omega
  have hpow : (2 ^ W) ^ idx = (2 ^ W) ^ m * (2 ^ W) ^ (idx - m) := by
    conv_lhs => rw [hk, pow_add]
  have hdiv : (lo + x * ((2 ^ W) ^ m * (2 ^ W) ^ (idx - m))) / (2 ^ W) ^ m =
      lo / (2 ^ W) ^ m + x * (2 ^ W) ^ (idx - m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm x ((2 ^ W) ^ m), Nat.mul_assoc]
    exact Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos W))
  rw [hpow, hdiv]
  have hk1 : idx - m = (idx - m - 1) + 1 := by omega
  rw [hk1, pow_add, pow_one, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

theorem lane_add_mul_eq {W idx lo x : ℕ} (hlo : lo < (2 ^ W) ^ idx) (hx : x < 2 ^ W) :
    lane W idx (lo + (x <<< (W * idx))) = x := by
  unfold lane
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (Nat.two_pow_pos W)), Nat.div_eq_of_lt hlo,
    Nat.zero_add, Nat.mod_eq_of_lt hx]

theorem lt_pow_add_shift {W idx lo x : ℕ} (hlo : lo < (2 ^ W) ^ idx) (hx : x < 2 ^ W) :
    lo + (x <<< (W * idx)) < (2 ^ W) ^ (idx + 1) := by
  rw [Nat.shiftLeft_eq, pow_mul, pow_succ]
  have h1 : (x + 1) * (2 ^ W) ^ idx ≤ 2 ^ W * (2 ^ W) ^ idx :=
    Nat.mul_le_mul_right _ hx
  nlinarith

theorem edge_le_of_le_walk {j1 j2 : ℕ}
    (h1 : 226353 ≤ j1 / 512) (h2 : j2 / 512 < 247755) (hle : j1 ≤ j2) : edge j1 ≤ edge j2 := by
  have hj2_lo : 226353 ≤ j2 / 512 := h1.trans (Nat.div_le_div_right hle)
  have h1_lt : 1 < edge j2 := by
    by_contra hle1
    have hle1' : edge j2 ≤ 1 := by omega
    have hlog := (walk_edge_le_index hj2_lo h2 (by decide : 0 < 1)).mp hle1'
    have h0 : logBinMax 1 = 0 := by simp [logBinMax, logBin]
    have hj2_ge : 226353 * 512 ≤ j2 := (Nat.le_div_iff_mul_le (by decide : 0 < 512)).mp hj2_lo
    omega
  have hj1_hi : j1 / 512 < 247755 := lt_of_le_of_lt (Nat.div_le_div_right hle) h2
  have hlog2 := (walk_edge_le_index hj2_lo h2 (by omega : 0 < edge j2)).mp le_rfl
  exact (walk_edge_le_index h1 hj1_hi (by omega : 0 < edge j2)).mpr (hle.trans hlog2)

inductive Tree32 where
  | leaf (v : ℕ)
  | node (l r : Tree32)

def mkTree32 : ℕ → ℕ → Tree32
  | 0, i => Tree32.leaf (Nat.mod (Nat.shiftRight lower (Nat.mul 288 (16 * i))) (Nat.shiftLeft 1 288))
  | d + 1, i => Tree32.node (mkTree32 d i) (mkTree32 d (i + (1 <<< d)))

set_option maxHeartbeats 0 in
def lowerTree32 : {t : Tree32 // t = mkTree32 5 0} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

def treeGet5 : Tree32 → ℕ → ℕ → ℕ
  | Tree32.leaf v, _, _ => v
  | Tree32.node l r, bit, idx =>
    match Nat.beq (Nat.land idx bit) 0 with
    | true => treeGet5 l (Nat.shiftRight bit 1) idx
    | false => treeGet5 r (Nat.shiftRight bit 1) idx

def lowerAt16 (t : Tree32) (ju : ℕ) : ℕ :=
  treeGet5 t 16 (Nat.land (Nat.shiftRight ju 4) 31)

private theorem treeGet5_lowerTree32 :
    (List.range 32).all (fun r => decide (treeGet5 lowerTree32.1 16 r = lane 288 (16 * r) lower)) = true := by
  decide +kernel

private theorem lowerAt16_eq {j : ℕ} (hj : j % 16 = 0) :
    lowerAt16 lowerTree32.1 j = lane 288 (j % 512) lower := by
  unfold lowerAt16
  have hshr : Nat.shiftRight j 4 = j / 16 := Nat.shiftRight_eq_div_pow j 4
  have hand : Nat.land (j / 16) 31 = (j / 16) % 32 := by
    have hm := mask_mod (j / 16) 5
    change Nat.land (j / 16) 31 = (j / 16) % 32 at hm
    exact hm
  rw [hshr, hand]
  have hr : (j / 16) % 32 < 32 := Nat.mod_lt _ (by decide)
  have hdec := of_decide_eq_true (List.all_eq_true.mp treeGet5_lowerTree32 _ (List.mem_range.mpr hr))
  rw [hdec]
  have hmul : 16 * ((j / 16) % 32) = j % 512 := by omega
  rw [hmul]

theorem fastEdge_eq {j : ℕ} (hj : j % 16 = 0) :
    Nat.shiftRight (Nat.add (Nat.mul (seedAt (Nat.shiftRight j 9)).1 (lowerAt16 lowerTree32.1 j)) ((1 <<< 224) - 1)) 224 = edge j := by
  change (((seedAt (j >>> 9)).1 * lowerAt16 lowerTree32.1 j + ((1 <<< 224) - 1)) >>> 224) = edge j
  rw [lowerAt16_eq hj, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]
  change ((seedAt (j / 512)).1 * lane 288 (j % 512) lower + (2 ^ 224 - 1)) / 2 ^ 224 = edge j
  exact (edgeFast_eq j)

def onesFuel (W : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | _, 1 => 1
  | 0, _ => 0
  | fuel + 1, n =>
    let m := Nat.shiftRight n 1
    let oL := onesFuel W fuel m
    let oR := onesFuel W fuel (Nat.sub n m)
    Nat.add oL (Nat.shiftLeft oR (Nat.mul W m))

theorem onesFuel_eq (W : ℕ) :
    ∀ fuel n, n ≤ 2 ^ fuel → onesFuel W fuel n = Ap2PowMomentLaw.packed W n (fun _ => 1)
  | 0, n, hn => by
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [onesFuel, Ap2PowMomentLaw.packed, word]
  | fuel + 1, n, hn => by
    cases n with
    | zero => simp [onesFuel, Ap2PowMomentLaw.packed, word]
    | succ n1 =>
      cases n1 with
      | zero => simp [onesFuel, Ap2PowMomentLaw.packed, word]
      | succ n2 =>
        set n := n2 + 2
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := pow_succ' 2 fuel
        have hn' : n ≤ 2 * 2 ^ fuel := hpow ▸ hn
        have hm_eq : Nat.shiftRight n 1 = n / 2 := Nat.shiftRight_eq_div_pow n 1
        have hsub_eq : Nat.sub n (n / 2) = n - n / 2 := rfl
        have hltL : n / 2 ≤ 2 ^ fuel := by omega
        have hltR : n - n / 2 ≤ 2 ^ fuel := by omega
        have hones : onesFuel W (fuel + 1) n =
            Nat.add (onesFuel W fuel (Nat.shiftRight n 1))
              (Nat.shiftLeft (onesFuel W fuel (Nat.sub n (Nat.shiftRight n 1))) (Nat.mul W (Nat.shiftRight n 1))) := rfl
        rw [hones, hm_eq, hsub_eq, onesFuel_eq W fuel _ hltL, onesFuel_eq W fuel _ hltR]
        change Ap2PowMomentLaw.packed W (n / 2) (fun _ => 1) +
            (Ap2PowMomentLaw.packed W (n - n / 2) (fun _ => 1) <<< (W * (n / 2))) = _
        rw [Nat.shiftLeft_eq, pow_mul, mul_comm _ ((2 ^ W) ^ (n / 2))]
        have hadd : n / 2 + (n - n / 2) = n := by omega
        calc Ap2PowMomentLaw.packed W (n / 2) (fun _ => 1) +
              (2 ^ W) ^ (n / 2) * Ap2PowMomentLaw.packed W (n - n / 2) (fun _ => 1)
            = Ap2PowMomentLaw.packed W (n / 2 + (n - n / 2)) (fun _ => 1) :=
              (Ap2PowWords.split (2 ^ W) _ _ _).symm
          _ = Ap2PowMomentLaw.packed W n (fun _ => 1) := by rw [hadd]

def rampFuel (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (rampFuel W n) (Nat.shiftLeft n (Nat.mul W n))

def quadFuel (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (quadFuel W n) (Nat.shiftLeft (Nat.mul n n) (Nat.mul W n))

theorem rampFuel_eq (W : ℕ) (hW : 240 ≤ W) :
    ∀ n, rampFuel W n = Ap2PowMomentLaw.packed W n (fun m => m)
  | 0 => by simp [rampFuel, Ap2PowMomentLaw.packed, word]
  | n + 1 => by
    have hr := rampFuel_eq W hW n
    have hsp := Ap2PowWords.split (2 ^ W) n 1 (fun m => m)
    have h1 : Ap2PowMomentLaw.packed W 1 (fun m => n + m) = n := by
      simp [Ap2PowMomentLaw.packed, word]
    have hrw : rampFuel W (n + 1) = Nat.add (rampFuel W n) (Nat.shiftLeft n (Nat.mul W n)) := rfl
    conv_lhs => rw [hrw]; change rampFuel W n + (n <<< (W * n)); rw [Nat.add_comm]
    dsimp only [Ap2PowMomentLaw.packed] at hr h1 ⊢
    rw [Nat.shiftLeft_eq, pow_mul, mul_comm n ((2 ^ W) ^ n), hr, hsp, h1, Nat.add_comm]

theorem quadFuel_eq (W : ℕ) (hW : 240 ≤ W) :
    ∀ n, quadFuel W n = Ap2PowMomentLaw.packed W n (fun m => m * m)
  | 0 => by simp [quadFuel, Ap2PowMomentLaw.packed, word]
  | n + 1 => by
    have hq := quadFuel_eq W hW n
    have hsp := Ap2PowWords.split (2 ^ W) n 1 (fun m => m * m)
    have h1 : Ap2PowMomentLaw.packed W 1 (fun m => (n + m) * (n + m)) = n * n := by
      simp [Ap2PowMomentLaw.packed, word]
    have hrw : quadFuel W (n + 1) = Nat.add (quadFuel W n) (Nat.shiftLeft (Nat.mul n n) (Nat.mul W n)) := rfl
    conv_lhs => rw [hrw]; change quadFuel W n + ((n * n) <<< (W * n)); rw [Nat.add_comm]
    dsimp only [Ap2PowMomentLaw.packed] at hq h1 ⊢
    rw [Nat.shiftLeft_eq, pow_mul, mul_comm (n * n) ((2 ^ W) ^ n), hq, hsp, h1, Nat.add_comm]

structure RegFast where
  valid : Bool
  ilNn : Bool
  hIl : ℕ
  iuNn : Bool
  hIu : ℕ
  hConstHi : ℕ
  hConstLo : ℕ
  fNz : ℕ
  fNz11 : ℕ

def shift120 : ℤ := (1 <<< 120 : ℕ)
def lbConst : Box := sub ⟨jbCapB, (jbCapB : ℤ) + 1⟩ (point 4194304)

def cConstBox (r : Reg) : Box :=
  Ap2PowBoxes.times ((capB : ℤ) * F) (Ap2PowBoxes.add (Ap2PowBoxes.times r.mass lbConst) ⟨r.ll, r.lu⟩)

def mkRegFast (h840 f840d f840_11 : ℕ) (r : Reg) : RegFast :=
  let cConst := cConstBox r
  let fnz := Nat.mul f840d r.nz
  { valid := decide (0 ≤ cConst.lo + shift120 ∧ 0 ≤ cConst.hi + shift120)
    ilNn := decide (0 ≤ r.il)
    hIl := Nat.mul h840 r.il.natAbs
    iuNn := decide (0 ≤ r.iu)
    hIu := Nat.mul h840 r.iu.natAbs
    hConstHi := Nat.mul h840 (cConst.hi + shift120).toNat
    hConstLo := Nat.mul h840 (cConst.lo + shift120).toNat
    fNz := fnz
    fNz11 := Nat.add fnz f840_11 }

structure KConsts where
  dR : ℕ
  wsK : ℕ
  stepBin : ℕ
  facQ : ℕ
  facQm1 : ℕ
  boxScaleQ : ℕ
  h840 : ℕ
  f840d : ℕ
  f840_11 : ℕ
  fac200 : ℕ
  shift120H : ℕ
  uSc : ℕ
  capBv : ℕ
  c224m1v : ℕ
  c201v : ℕ
  c239m200v : ℕ
  top39Unit : ℕ
  ones64 : ℕ
  ramp64 : ℕ
  quad64 : ℕ
  biasShift64 : ℕ
  gMask64 : ℕ
  topMask64 : ℕ
  m64 : ℕ

set_option maxHeartbeats 0 in
def c64Ones : {x : ℕ // x = onesFuel 240 8 64} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def c64Ramp : {x : ℕ // x = rampFuel 240 64} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def c64Quad : {x : ℕ // x = quadFuel 240 64} := by refine ⟨?v, ?h⟩; case h => reduce; rfl

def mkKConsts (k : ℕ) : KConsts :=
  let dR := 1 <<< k
  let q := 4 * dR
  let f := fac q
  let h840 := 840 * phiWheel
  let o64 := c64Ones.1
  let r64 := c64Ramp.1
  let q64 := c64Quad.1
  let t39 := Nat.shiftLeft ((1 <<< 39) - 1) 201
  { dR := dR
    wsK := ws k
    stepBin := dR * ws k
    facQ := f
    facQm1 := f - 1
    boxScaleQ := boxScale q
    h840 := h840
    f840d := 840 * f * dValK k
    f840_11 := 840 * f * 11
    fac200 := f <<< 200
    shift120H := h840 <<< 120
    uSc := uScale
    capBv := capB
    c224m1v := (1 <<< 224) - 1
    c201v := 1 <<< 201
    c239m200v := (1 <<< 239) - (1 <<< 200)
    top39Unit := t39
    ones64 := o64
    ramp64 := r64
    quad64 := q64
    biasShift64 := o64 * ((1 <<< 239) - (1 <<< 200))
    gMask64 := o64 <<< 239
    topMask64 := o64 * t39
    m64 := (1 <<< (240 * 64)) - 1 }

set_option maxHeartbeats 0 in
def kc0 : {x : KConsts // x = mkKConsts 0} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def kc1 : {x : KConsts // x = mkKConsts 1} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def kc2 : {x : KConsts // x = mkKConsts 2} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def kc3 : {x : KConsts // x = mkKConsts 3} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def kc4 : {x : KConsts // x = mkKConsts 4} := by refine ⟨?v, ?h⟩; case h => reduce; rfl

def kConstsOf : ℕ → KConsts
  | 0 => kc0.1
  | 1 => kc1.1
  | 2 => kc2.1
  | 3 => kc3.1
  | _ => kc4.1

theorem kConstsOf_eq {k : ℕ} (hk : k ≤ 4) : kConstsOf k = mkKConsts k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact kc0.2
  · exact kc1.2
  · exact kc2.2
  · exact kc3.2
  · exact kc4.2

set_option maxHeartbeats 0 in
def rf0_0 : {x : RegFast // x = mkRegFast kc0.1.h840 kc0.1.f840d kc0.1.f840_11 initWalkState.reg} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def rf0_1 : {x : RegFast // x = mkRegFast kc1.1.h840 kc1.1.f840d kc1.1.f840_11 initWalkState.reg} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def rf0_2 : {x : RegFast // x = mkRegFast kc2.1.h840 kc2.1.f840d kc2.1.f840_11 initWalkState.reg} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def rf0_3 : {x : RegFast // x = mkRegFast kc3.1.h840 kc3.1.f840d kc3.1.f840_11 initWalkState.reg} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 0 in
def rf0_4 : {x : RegFast // x = mkRegFast kc4.1.h840 kc4.1.f840d kc4.1.f840_11 initWalkState.reg} := by refine ⟨?v, ?h⟩; case h => reduce; rfl

def rf0Of : ℕ → RegFast
  | 0 => rf0_0.1
  | 1 => rf0_1.1
  | 2 => rf0_2.1
  | 3 => rf0_3.1
  | _ => rf0_4.1

theorem rf0Of_eq {k : ℕ} (hk : k ≤ 4) :
    rf0Of k = mkRegFast (kConstsOf k).h840 (kConstsOf k).f840d (kConstsOf k).f840_11 initWalkState.reg := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact rf0_0.2
  · exact rf0_1.2
  · exact rf0_2.2
  · exact rf0_3.2
  · exact rf0_4.2

def nextThresh (capBv : ℕ) : List (ℕ × ℤ × ℕ) → ℕ
  | [] => 13824000000001
  | (d', _, _) :: _ => Nat.mul d' capBv


def checkEndpointsFast (k : ℕ) : Bool :=
  let n := NGrid k - 1
  let eStart := edgeFast (2 ^ k * JStart k)
  let eEnd := edgeFast (2 ^ k * (JStart k + ws k * n))
  decide (k ≤ 4 ∧ 0 < n ∧ eStart ≤ 1000000000000 ∧ xCutK k ≤ eEnd)

private theorem hq2_of_le4 {k : ℕ} (hk : k ≤ 4) :
    4 * 2 ^ k = 4 ∨ 4 * 2 ^ k = 8 ∨ 4 * 2 ^ k = 16 ∨ 4 * 2 ^ k = 32 ∨ 4 * 2 ^ k = 64 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hdR_dvd_of_le4 {k : ℕ} (hk : k ≤ 4) : 2 ^ k ∣ 4194304 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem oddResidues_coprime {k u : ℕ} (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) :
    ((oddResidues k).getD u 0).Coprime (4 * 2 ^ k) := by
  have hu_len : u < (oddResidues k).length := (oddResidues_len hk).symm ▸ hu
  have hmem : (oddResidues k).getD u 0 ∈ oddResidues k := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len, Option.getD_some] using
      List.getElem_mem hu_len
  have h_all : ∀ k' ≤ 4, (oddResidues k').all (fun r => decide (r.Coprime (4 * 2 ^ k'))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (h_all k hk) _ hmem)

private theorem hdenW_sound {k : ℕ} (hk : k ≤ 4) :
    ErrorBound (4 * 2 ^ k) wheel ((phiWheel : ℝ) / ((wheel : ℝ) * (4 * 2 ^ k).totient)) (eValK k) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · simpa [eValK] using wheel4
  · simpa [eValK] using wheel8
  · simpa [eValK] using wheel16
  · simpa [eValK] using wheel32
  · simpa [eValK] using wheel64

private theorem hepW_sound {k : ℕ} (hk : k ≤ 4) :
    AtEndpoint (4 * 2 ^ k) wheel ((phiWheel : ℝ) / ((wheel : ℝ) * (4 * 2 ^ k).totient)) capB (e0ValK k) := by
  intro a' ha' hc'
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · change |(count 4 wheel a' capB : ℝ) - ((phiWheel : ℝ) / ((wheel : ℝ) * (4 : ℕ).totient)) * capB| ≤ (e0ValK 0 : ℝ)
    simpa [e0ValK, wheel, phiWheel] using cutoff (by decide) (by rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num) correct4 epTest4 ha' hc'
  · change |(count 8 wheel a' capB : ℝ) - ((phiWheel : ℝ) / ((wheel : ℝ) * (8 : ℕ).totient)) * capB| ≤ (e0ValK 1 : ℝ)
    simpa [e0ValK, wheel, phiWheel] using cutoff (by decide) (by rw [show (8 : ℕ) = 2 ^ 3 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num) correct8 epTest8 ha' hc'
  · change |(count 16 wheel a' capB : ℝ) - ((phiWheel : ℝ) / ((wheel : ℝ) * (16 : ℕ).totient)) * capB| ≤ (e0ValK 2 : ℝ)
    simpa [e0ValK, wheel, phiWheel] using cutoff (by decide) (by rw [show (16 : ℕ) = 2 ^ 4 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num) correct16 epTest16 ha' hc'
  · change |(count 32 wheel a' capB : ℝ) - ((phiWheel : ℝ) / ((wheel : ℝ) * (32 : ℕ).totient)) * capB| ≤ (e0ValK 3 : ℝ)
    simpa [e0ValK, wheel, phiWheel] using cutoff (by decide) (by rw [show (32 : ℕ) = 2 ^ 5 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num) correct32 epTest32 ha' hc'
  · change |(count 64 wheel a' capB : ℝ) - ((phiWheel : ℝ) / ((wheel : ℝ) * (64 : ℕ).totient)) * capB| ≤ (e0ValK 4 : ℝ)
    simpa [e0ValK, wheel, phiWheel] using cutoff (by decide) (by rw [show (64 : ℕ) = 2 ^ 6 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num) correct64 epTest64 ha' hc'

private theorem hD_of_le4 {k : ℕ} (hk : k ≤ 4) : 67 * eValK k + 50 * e0ValK k ≤ 50 * dValK k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem grid_step_sound {k u j l uVal : ℕ} {wLoL wHiU : ℤ} {st st' : WalkState}
    (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) (hinv : WalkInv st)
    (hj_lo1 : 226353 ≤ (2 ^ k * j) / 512) (hj_lo2 : (2 ^ k * j) / 512 < 247755)
    (hj_hi1 : 226353 ≤ (2 ^ k * (j + ws k)) / 512) (hj_hi2 : (2 ^ k * (j + ws k)) / 512 < 247755)
    (hl_eq : l = edge (2 ^ k * j)) (hu_eq : uVal = edge (2 ^ k * (j + ws k)))
    (hl_big : 4194305 ≤ l) (hu_big : 4194305 ≤ uVal) (hlu : l ≤ uVal) (hu_cap : uVal ≤ 13824000000000)
    (hd_l : st.dCur = l / capB) (hdu27 : uVal / capB ≤ 27200) (hdu_ge : st.dCur ≤ uVal / capB)
    (hst' : st' = advanceReg (uVal / capB) st)
    (hwLo_eq : wLoL = (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) j).lo)
    (hwHi_eq : wHiU = (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (j + ws k)).hi)
    (hcheck : loLimit (4 * 2 ^ k) uVal (840 * (phiWheel : ℤ) * (centerUse capB l (2 ^ k * j) jbCapB st.reg).lo -
        840 * (fac (4 * 2 ^ k) : ℤ) * (st.reg.nz : ℤ) * (dValK k : ℤ) * (((2 ^ k * j : ℕ) : ℤ) + 1))
        (budFloor (max 1000000000000 l) (2 ^ k * (j + ws k) + 1) uVal) ≤ wLoL ∧
      wHiU ≤ hiLimit (4 * 2 ^ k) (max 1000000000000 l) (840 * (phiWheel : ℤ) * (centerUse capB uVal (2 ^ k * (j + ws k)) jbCapB st'.reg).hi +
        840 * (fac (4 * 2 ^ k) : ℤ) * ((st'.reg.nz : ℤ) * (dValK k : ℤ) + 11) * (((2 ^ k * (j + ws k) : ℕ) : ℤ) + 1))
        (budFloor (max 1000000000000 l) (2 ^ k * (j + ws k) + 1) uVal)) :
    ∀ n : ℕ, max 1000000000000 l ≤ n → n ≤ uVal →
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  intro n hn_lo hn_hi
  set q := 4 * 2 ^ k
  set dR := 2 ^ k
  set a := (oddResidues k).getD u 0
  have hq2 : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64 := hq2_of_le4 hk
  have hq_pos : 0 < q := by omega
  have hdR_pos : 0 < dR := Nat.two_pow_pos k
  have hdR_dvd : dR ∣ 4194304 := hdR_dvd_of_le4 hk
  have ha_lt : a < q := oddResidues_lt hk hu
  have ha_cop : a.Coprime q := oddResidues_coprime hk hu
  have hdenW : ErrorBound q wheel ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) (eValK k) := hdenW_sound hk
  have hepW : AtEndpoint q wheel ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) capB (e0ValK k) := hepW_sound hk
  have hD : 67 * eValK k + 50 * e0ValK k ≤ 50 * dValK k := hD_of_le4 hk
  have hlog_l : logBinMax l = dR * j := by rw [hl_eq]; exact logBinMax_edge_eq hj_lo1 hj_lo2 (hl_eq ▸ hl_big)
  have hlog_u : logBinMax uVal = dR * (j + ws k) := by rw [hu_eq]; exact logBinMax_edge_eq hj_hi1 hj_hi2 (hu_eq ▸ hu_big)
  have hdiv_l : logBinMax l / dR = j := by rw [hlog_l, Nat.mul_div_cancel_left _ hdR_pos]
  have hdiv_u : logBinMax uVal / dR = j + ws k := by rw [hlog_u, Nat.mul_div_cancel_left _ hdR_pos]
  let wL := times (dR : ℤ) (shortCoarseExact (4194304 / dR) q capB a j)
  let wU := times (dR : ℤ) (shortCoarseExact (4194304 / dR) q capB a (j + ws k))
  have hwL_enc : wL.lo ≤ (times (dR : ℤ) (shortBox (4194304 / dR) q capB a (logBinMax l / dR))).lo ∧
      (times (dR : ℤ) (shortBox (4194304 / dR) q capB a (logBinMax l / dR))).hi ≤ wL.hi := by
    rw [hdiv_l]
    have hsc := shortCoarseExact_enclosed hq_pos (4194304 / dR) capB a j
    have h0 : (0 : ℤ) ≤ dR := Int.natCast_nonneg dR
    simp only [wL, times, if_pos h0]
    exact ⟨mul_le_mul_of_nonneg_left hsc.1 h0, mul_le_mul_of_nonneg_left hsc.2 h0⟩
  have hwU_enc : wU.lo ≤ (times (dR : ℤ) (shortBox (4194304 / dR) q capB a (logBinMax uVal / dR))).lo ∧
      (times (dR : ℤ) (shortBox (4194304 / dR) q capB a (logBinMax uVal / dR))).hi ≤ wU.hi := by
    rw [hdiv_u]
    have hsc := shortCoarseExact_enclosed hq_pos (4194304 / dR) capB a (j + ws k)
    have h0 : (0 : ℤ) ≤ dR := Int.natCast_nonneg dR
    simp only [wU, times, if_pos h0]
    exact ⟨mul_le_mul_of_nonneg_left hsc.1 h0, mul_le_mul_of_nonneg_left hsc.2 h0⟩
  have hboxL := box_sound_of hq2 hdR_pos hdR_dvd ha_lt ha_cop hdenW hepW hD hwL_enc (by omega) (by unfold xMax; omega)
  have hboxU := box_sound_of hq2 hdR_pos hdR_dvd ha_lt ha_cop hdenW hepW hD hwU_enc (by omega) (by unfold xMax; omega)
  have hreg_l : st.reg = record (l / capB) := by rw [← hd_l]; exact hinv.2.1
  have hinv' := advanceReg_inv hinv hdu_ge hdu27
  have hreg_u : st'.reg = record (uVal / capB) := by rw [hst']; exact hinv'.2.1
  have hc_l_eq : centerUse capB l (dR * j) jbCapB st.reg = center 4194304 capB l := by
    rw [hreg_l, ← hlog_l, ← jbCapB_eq]; exact center_use capB l
  have hnz_l_eq : st.reg.nz = (nonzeroDivs capB l).card := by
    rw [hreg_l]; exact nz_use capB l
  have hc_u_eq : centerUse capB uVal (dR * (j + ws k)) jbCapB st'.reg = center 4194304 capB uVal := by
    rw [hreg_u, ← hlog_u, ← jbCapB_eq]; exact center_use capB uVal
  have hnz_u_eq : st'.reg.nz = (nonzeroDivs capB uVal).card := by
    rw [hreg_u]; exact nz_use capB uVal
  have hwLo_val : wL.lo = wLoL := by
    have h0 : (0 : ℤ) ≤ dR := Int.natCast_nonneg dR
    have hcast : (dR : ℤ) = (2 : ℤ) ^ k := by dsimp only [dR]; exact Nat.cast_pow 2 k
    rw [hwLo_eq]; dsimp only [wL, times]; rw [if_pos h0, hcast]
  have hwHi_val : wU.hi = wHiU := by
    have h0 : (0 : ℤ) ≤ dR := Int.natCast_nonneg dR
    have hcast : (dR : ℤ) = (2 : ℤ) ^ k := by dsimp only [dR]; exact Nat.cast_pow 2 k
    rw [hwHi_eq]; dsimp only [wU, times]; rw [if_pos h0, hcast]
  let cLo : ℤ := 840 * (phiWheel : ℤ) * (centerUse capB l (dR * j) jbCapB st.reg).lo -
    840 * (fac q : ℤ) * (st.reg.nz : ℤ) * (dValK k : ℤ) * (((dR * j : ℕ) : ℤ) + 1)
  let cHi : ℤ := 840 * (phiWheel : ℤ) * (centerUse capB uVal (dR * (j + ws k)) jbCapB st'.reg).hi +
    840 * (fac q : ℤ) * ((st'.reg.nz : ℤ) * (dValK k : ℤ) + 11) * (((dR * (j + ws k) : ℕ) : ℤ) + 1)
  have hloZ : (boxWith wL q (dValK k) l).lo = (fac q : ℤ) * wLoL + cLo := by
    dsimp only [boxWith, cLo]; rw [← hc_l_eq, ← hnz_l_eq, hlog_l, hwLo_val]
    exact add_sub_assoc _ _ _
  have hpsi_l_raw : ((fac q : ℤ) * wLoL + cLo : ℝ) ≤ (boxScale q : ℝ) * psi q a l := by
    have h1 := hboxL.1
    rw [hloZ, Int.cast_add, Int.cast_mul] at h1
    exact h1
  have hpsi_l : ((fac q : ℤ) * wLoL + cLo : ℝ) ≤ (boxScale q : ℝ) * psi q a (max 1000000000000 l) := by
    have hbox_nn : (0 : ℝ) ≤ boxScale q := Nat.cast_nonneg _
    exact hpsi_l_raw.trans (mul_le_mul_of_nonneg_left (psi_mono q a (le_max_right _ _)) hbox_nn)
  have hhiZ : (boxWith wU q (dValK k) uVal).hi = (fac q : ℤ) * wHiU + cHi := by
    dsimp only [boxWith, cHi]; rw [← hc_u_eq, ← hnz_u_eq, hlog_u, hwHi_val]
    exact add_assoc _ _ _
  have hpsi_u : (boxScale q : ℝ) * psi q a uVal ≤ ((fac q : ℤ) * wHiU + cHi : ℝ) := by
    have h2 := hboxU.2
    rw [hhiZ, Int.cast_add, Int.cast_mul] at h2
    exact h2
  have hlog_u_le : (4194304 : ℝ) * Real.log (uVal : ℝ) ≤ ((dR * (j + ws k) + 1 : ℕ) : ℝ) := by
    have hbin := (bin_le_log 4194304 (by norm_num) (by omega : 0 < uVal)).2
    have hbin' : Real.log (uVal : ℝ) < (((dR * (j + ws k) : ℕ) : ℝ) + 1) / 4194304 := by
      rw [← hlog_u]; exact hbin
    have h4 : (4194304 : ℝ) * Real.log (uVal : ℝ) ≤ (((dR * (j + ws k) : ℕ) : ℝ) + 1) := by linarith
    simpa only [Nat.cast_add, Nat.cast_one] using h4
  have hbud := budFloor_le (l := max 1000000000000 l) (n := n) (u := uVal) (ju1 := dR * (j + ws k) + 1)
    (le_max_left _ _) hn_lo hn_hi hu_cap (by omega) hlog_u_le
  exact slab_of_limits hq_pos hpsi_l hpsi_u (le_max_left _ _) hn_lo hn_hi hbud hcheck.1 hcheck.2

theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl

theorem ble_eq_false_lt {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have ht : Nat.ble a b = true := Nat.ble_eq.mpr (Nat.le_of_not_lt hle)
  rw [h] at ht; contradiction

private theorem lane_240_succ (m X : ℕ) : lane 240 (m + 1) X = lane 240 m (X / 2 ^ 240) := by
  unfold lane
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
    show 240 * (m + 1) = 240 + 240 * m from by ring]

private theorem testBit_add_mul_two_pow_lt {a c b : ℕ} (hb : b < 240) :
    (a + 2 ^ 240 * c).testBit b = a.testBit b := by
  have hmod : (a + 2 ^ 240 * c) % 2 ^ 240 = a % 2 ^ 240 := by
    rw [Nat.mul_comm, Nat.add_mul_mod_self_right]
  have h1 := Nat.testBit_mod_two_pow (a + 2 ^ 240 * c) 240 b
  have h2 := Nat.testBit_mod_two_pow a 240 b
  simp only [hb, decide_true, Bool.true_and] at h1 h2
  rw [← h1, hmod, h2]

private theorem testBit_add_mul_two_pow_ge {a c b : ℕ} (ha : a < 2 ^ 240) (hb : 240 ≤ b) :
    (a + 2 ^ 240 * c).testBit b = c.testBit (b - 240) := by
  conv_lhs => rw [show b = 240 + (b - 240) from by omega, ← Nat.testBit_shiftRight,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ 240) c,
    Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 240), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem land_split_two_pow_240 {x y M N : ℕ} (hx : x < 2 ^ 240) (hM : M < 2 ^ 240) :
    ((x + 2 ^ 240 * y) &&& (M + 2 ^ 240 * N)) = (x &&& M) + 2 ^ 240 * (y &&& N) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and]
  by_cases hb : b < 240
  · rw [testBit_add_mul_two_pow_lt hb, testBit_add_mul_two_pow_lt hb,
      testBit_add_mul_two_pow_lt hb, Nat.testBit_and]
  · have h240 : 240 ≤ b := Nat.le_of_not_lt hb
    have h3 : x &&& M < 2 ^ 240 := Nat.lt_of_le_of_lt Nat.and_le_right hM
    rw [testBit_add_mul_two_pow_ge hx h240, testBit_add_mul_two_pow_ge hM h240,
      testBit_add_mul_two_pow_ge h3 h240, Nat.testBit_and]

private theorem sub_add_mul_eq {p0 B Q P' bias' : ℕ} (h1 : B ≤ p0) (h2 : bias' ≤ P') :
    (p0 + Q * P') - (B + Q * bias') = (p0 - B) + Q * (P' - bias') := by
  rw [Nat.mul_sub_left_distrib]
  have hq : Q * bias' ≤ Q * P' := Nat.mul_le_mul_left Q h2
  omega

private theorem sub_add_mul_borrow {p0 B Q P' bias' : ℕ} (hB : B ≤ Q) (_hlt : p0 < B) (hP' : bias' < P') :
    (p0 + Q * P') - (B + Q * bias') = (Q + p0 - B) + Q * (P' - bias' - 1) := by
  have h1 : P' = bias' + 1 + (P' - bias' - 1) := by omega
  have hle : B + Q * bias' ≤ Q + p0 + Q * bias' :=
    Nat.add_le_add_right (hB.trans (Nat.le_add_right Q p0)) (Q * bias')
  conv_lhs => rw [h1, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [show p0 + (Q * bias' + Q + Q * (P' - bias' - 1)) = (Q + p0 + Q * bias') + Q * (P' - bias' - 1) by ring,
    Nat.sub_add_comm hle, Nat.add_sub_add_right]

private theorem div_gt_of_mod_lt {p0 B Q P' bias' : ℕ} (hle : B + Q * bias' ≤ p0 + Q * P') (hlt : p0 < B) :
    bias' < P' := by
  by_contra h
  have h1 : P' ≤ bias' := Nat.le_of_not_lt h
  have h2 : Q * P' ≤ Q * bias' := Nat.mul_le_mul_left Q h1
  omega

private theorem div_le_of_mod_lt {p0 B Q P' bias' : ℕ} (hle : B + Q * bias' ≤ p0 + Q * P') (hp0 : p0 < Q) :
    bias' ≤ P' := by
  by_contra h
  have h1 : P' + 1 ≤ bias' := Nat.lt_of_not_ge h
  have h2 : Q * (P' + 1) ≤ Q * bias' := Nat.mul_le_mul_left Q h1
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

private theorem sub_lt_of_lt {a b G : ℕ} (h : a < b) (hb : b ≤ G) : a + G - b < G := by omega

theorem swar_unbias_le {x y A B : ℕ} (hAB : B ≤ A) (h1 : A - B ≤ y) (h2 : x ≤ y - (A - B)) :
    (x : ℤ) - (B : ℤ) ≤ (y : ℤ) - (A : ℤ) := by omega

theorem swar_unbias_ge {x y A B : ℕ} (hAB : B ≤ A) (h1 : A - B ≤ x) (h2 : x - (A - B) ≤ y) :
    (x : ℤ) - (A : ℤ) ≤ (y : ℤ) - (B : ℤ) := by omega

private theorem packed_one_succ (W len : ℕ) :
    Ap2PowMomentLaw.packed W (len + 1) (fun _ => 1) = 1 + 2 ^ W * Ap2PowMomentLaw.packed W len (fun _ => 1) := by
  have h1 : 1 = Ap2PowMomentLaw.packed W 1 (fun _ => 1) := by simp [Ap2PowMomentLaw.packed, word]
  have hsp := Ap2PowWords.split (2 ^ W) 1 len (fun _ => 1)
  rw [Nat.add_comm 1 len] at hsp
  simpa only [pow_one, ← h1] using hsp

private theorem swar_sub_bias_b (p0 B Q P' bias' M P bias topMask ones' : ℕ)
    (hB_lt_Q : B < Q)
    (hP_eq : P = p0 + Q * P')
    (hbias_eq : bias = B + Q * bias')
    (htop_eq : topMask = M + Q * (ones' * M))
    (hBQ239 : 2 ^ 239 + B ≤ Q) (hQ240 : Q = 2 ^ 240)
    (hM_bit : M.testBit 239 = true)
    (hbias_le : bias ≤ P) (hland0 : Nat.land (P - bias) topMask = 0) : B ≤ p0 := by
  by_contra hlt
  have hp0_lt_B : p0 < B := Nat.lt_of_not_ge hlt
  have hP'_pos : bias' < P' :=
    div_gt_of_mod_lt (by rw [← hP_eq, ← hbias_eq]; exact hbias_le) hp0_lt_B
  set rem := Q + p0 - B
  set hi := P' - bias' - 1
  have hdiff_eq : P - bias = rem + Q * hi := by
    rw [hP_eq, hbias_eq]
    exact sub_add_mul_borrow hB_lt_Q.le hp0_lt_B hP'_pos
  have hrem_lo : 2 ^ 239 ≤ rem :=
    Nat.le_sub_of_add_le (hBQ239.trans (Nat.le_add_right Q p0))
  have hrem_hi : rem < Q :=
    Nat.sub_lt_left_of_lt_add (hB_lt_Q.le.trans (Nat.le_add_right _ _)) (by omega : Q + p0 < B + Q)
  have hQ239 : Q = 2 * 2 ^ 239 := hQ240 ▸ pow_succ' 2 239
  have hrem_div : rem / 2 ^ 239 = 1 := by
    have hrem_lt2 : rem < 2 * 2 ^ 239 := hQ239 ▸ hrem_hi
    have hsub_lt : rem - 2 ^ 239 < 2 ^ 239 :=
      Nat.sub_lt_left_of_lt_add hrem_lo (by simpa only [two_mul] using hrem_lt2)
    calc rem / 2 ^ 239 = ((rem - 2 ^ 239) + 2 ^ 239 * 1) / 2 ^ 239 := by
          rw [Nat.mul_one, Nat.sub_add_cancel hrem_lo]
      _ = (rem - 2 ^ 239) / 2 ^ 239 + 1 := Nat.add_mul_div_left _ _ (Nat.two_pow_pos 239)
      _ = 0 + 1 := by rw [Nat.div_eq_of_lt hsub_lt]
      _ = 1 := rfl
  have hbit_rem : rem.testBit 239 = true := by
    have ht : (rem >>> 239).testBit 0 = rem.testBit (239 + 0) := Nat.testBit_shiftRight rem
    rw [Nat.add_zero] at ht
    rw [← ht, Nat.shiftRight_eq_div_pow, hrem_div]
    decide
  have hbit_diff : (P - bias).testBit 239 = true := by
    rw [hdiff_eq, hQ240, testBit_add_mul_two_pow_lt (by decide : 239 < 240)]
    exact hbit_rem
  have hbit_mask : topMask.testBit 239 = true := by
    rw [htop_eq, hQ240, testBit_add_mul_two_pow_lt (by decide : 239 < 240)]
    exact hM_bit
  have hbit_lhs : (Nat.land (P - bias) topMask).testBit 239 = true := by
    rw [nat_land_eq, Nat.testBit_and, hbit_diff, hbit_mask]; decide
  have hbit0 : (Nat.land (P - bias) topMask).testBit 239 = false := by rw [hland0, Nat.zero_testBit]
  have hne : (true : Bool) ≠ false := by decide
  exact hne (hbit_lhs.symm.trans hbit0)

theorem swar_sub_bias :
    ∀ (len P : ℕ),
      P < (2 ^ 240) ^ len →
      Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200) ≤ P →
      Nat.land (P - Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
        (Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (((1 <<< 39) - 1) <<< 201)) = 0 →
      ∀ m < len, (2 ^ 239 - 2 ^ 200) ≤ lane 240 m P ∧ lane 240 m P - (2 ^ 239 - 2 ^ 200) < 2 ^ 201
  | 0, _, _, _, _, m, hm => by omega
  | len + 1, P, hP_lt, hbias_le, hland0, m, hm => by
    set B := 2 ^ 239 - 2 ^ 200
    set M := ((1 <<< 39) - 1) <<< 201
    set ones := Ap2PowMomentLaw.packed 240 (len + 1) (fun _ => 1)
    set bias := ones * B
    set topMask := ones * M
    set Q := 2 ^ 240
    set p0 := P % Q
    set P' := P / Q
    have hP_eq : P = p0 + Q * P' := by dsimp only [p0, P']; rw [Nat.add_comm, Nat.div_add_mod]
    have hp0_lt : p0 < Q := Nat.mod_lt _ (Nat.two_pow_pos 240)
    have hP'_lt : P' < Q ^ len := by
      rw [pow_succ'] at hP_lt
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 240)).mpr (by simpa only [Nat.mul_comm] using hP_lt)
    set ones' := Ap2PowMomentLaw.packed 240 len (fun _ => 1)
    set bias' := ones' * B
    set topMask' := ones' * M
    have hbias_eq : bias = B + Q * bias' := by
      dsimp only [bias, bias', ones, ones', Q]
      rw [packed_one_succ]; ring
    have htop_eq : topMask = M + Q * topMask' := by
      dsimp only [topMask, topMask', ones, ones', Q]
      rw [packed_one_succ]; ring
    have hB_lt_Q : B < Q :=
      lt_trans (Nat.sub_lt (Nat.two_pow_pos 239) (Nat.two_pow_pos 200))
        (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 239 < 240))
    have hM_lt_Q : M < Q := by
      dsimp only [M, Q]
      rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
      have h39 : 2 ^ 39 - 1 < 2 ^ 39 := Nat.sub_lt (Nat.two_pow_pos 39) (by omega)
      calc (2 ^ 39 - 1) * 2 ^ 201 < 2 ^ 39 * 2 ^ 201 := Nat.mul_lt_mul_of_pos_right h39 (Nat.two_pow_pos 201)
        _ = 2 ^ 240 := by rw [← pow_add]
    have hQ_pos : 0 < Q := Nat.two_pow_pos 240
    have hBQ239 : 2 ^ 239 + B ≤ Q := by
      dsimp only [Q, B]
      calc 2 ^ 239 + (2 ^ 239 - 2 ^ 200) ≤ 2 ^ 239 + 2 ^ 239 := Nat.add_le_add_left (Nat.sub_le _ _) _
        _ = 2 * 2 ^ 239 := (two_mul _).symm
        _ = 2 ^ 240 := (pow_succ' 2 239).symm
    have hM_bit : M.testBit 239 = true := by
      dsimp only [M]; rw [Nat.testBit_shiftLeft]; decide
    have hB_le_p0 : B ≤ p0 :=
      swar_sub_bias_b p0 B Q P' bias' M P bias topMask ones' hB_lt_Q hP_eq hbias_eq htop_eq hBQ239 rfl hM_bit hbias_le hland0
    have hbias'_le : bias' ≤ P' :=
      div_le_of_mod_lt (by rw [← hP_eq, ← hbias_eq]; exact hbias_le) hp0_lt
    have hdiff_eq : P - bias = (p0 - B) + Q * (P' - bias') := by
      rw [hP_eq, hbias_eq]
      exact sub_add_mul_eq hB_le_p0 hbias'_le
    have hland_split : Nat.land (P - bias) topMask =
        Nat.land (p0 - B) M + Q * Nat.land (P' - bias') topMask' := by
      rw [hdiff_eq, htop_eq]
      simp only [nat_land_eq]
      dsimp only [Q]
      exact land_split_two_pow_240 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp0_lt) hM_lt_Q
    rw [hland_split] at hland0
    have hl0 : Nat.land (p0 - B) M = 0 := Nat.eq_zero_of_add_eq_zero_right hland0
    have hmul0 : Q * Nat.land (P' - bias') topMask' = 0 := Nat.eq_zero_of_add_eq_zero_left hland0
    have hl1 : Nat.land (P' - bias') topMask' = 0 :=
      (Nat.mul_eq_zero.mp hmul0).resolve_left hQ_pos.ne'
    cases m with
    | zero =>
      have hl_zero : lane 240 0 P = p0 := by
        unfold lane; simp [p0, Q]
      rw [hl_zero]
      refine ⟨hB_le_p0, ?_⟩
      have hlt240 : p0 - B < 2 ^ 240 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp0_lt
      have hshr_and : Nat.land ((p0 - B) >>> 201) (Nat.sub (Nat.shiftLeft 1 39) 1) = (Nat.land (p0 - B) M) >>> 201 := by
        simp only [nat_land_eq, nat_sub_eq, nat_shl_eq]
        dsimp only [M]
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
        have h201 : 201 ≤ 201 + j := by omega
        simp only [ge_iff_le, h201, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
      have hmod39 : ((p0 - B) >>> 201) % (1 <<< 39) = 0 := by
        rw [← mask_mod, hshr_and, hl0, Nat.shiftRight_eq_div_pow, Nat.zero_div]
      have hlt39 : (p0 - B) / 2 ^ 201 < 2 ^ 39 := by
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 201)).mpr (by simpa only [← pow_add] using hlt240)
      rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow] at hmod39
      rw [Nat.mod_eq_of_lt hlt39] at hmod39
      exact (Nat.div_eq_zero_iff.mp hmod39).resolve_left (Nat.two_pow_pos 201).ne'
    | succ m' =>
      rw [lane_240_succ]
      exact swar_sub_bias len P' hP'_lt hbias'_le hl1 m' (by omega)

theorem lane_sub_packed_ones (B : ℕ) (hB : B < 2 ^ 240) :
    ∀ (len P : ℕ), P < (2 ^ 240) ^ len →
      (∀ m < len, B ≤ lane 240 m P) →
      ∀ m < len, lane 240 m (P - Ap2PowMomentLaw.packed 240 len (fun _ => 1) * B) = lane 240 m P - B
  | 0, _, _, _, m, hm => by omega
  | len + 1, P, hP_lt, hge, m, hm => by
    set Q := 2 ^ 240
    set p0 := P % Q
    set P' := P / Q
    have hP_eq : P = p0 + Q * P' := by dsimp only [p0, P']; rw [Nat.add_comm, Nat.div_add_mod]
    have hP'_lt : P' < Q ^ len := by
      rw [pow_succ'] at hP_lt
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 240)).mpr (by simpa only [Nat.mul_comm] using hP_lt)
    have hp0_eq : lane 240 0 P = p0 := by unfold lane; simp [p0, Q]
    have hB_le_p0 : B ≤ p0 := hp0_eq ▸ hge 0 (by omega)
    have hge' : ∀ m' < len, B ≤ lane 240 m' P' := by
      intro m' hm'
      have h := hge (m' + 1) (by omega)
      rwa [lane_240_succ] at h
    set bias' := Ap2PowMomentLaw.packed 240 len (fun _ => 1) * B
    have hbias_eq : Ap2PowMomentLaw.packed 240 (len + 1) (fun _ => 1) * B = B + Q * bias' := by
      dsimp only [bias', Q]
      rw [packed_one_succ]; ring
    have hbias'_le : bias' ≤ P' := by
      have : ∀ k X, X < Q ^ k → (∀ r < k, B ≤ lane 240 r X) → Ap2PowMomentLaw.packed 240 k (fun _ => 1) * B ≤ X := by
        intro k
        induction k with
        | zero => intro _ _ _; simp [Ap2PowMomentLaw.packed, word]
        | succ k ihk =>
          intro X hXk hkge
          have hX_eq : X = X % Q + Q * (X / Q) := by rw [Nat.add_comm, Nat.div_add_mod]
          have hX0 : B ≤ X % Q := by simpa only [lane, Nat.mul_zero, Nat.shiftRight_zero, Q] using hkge 0 (by omega)
          have hX'_lt : X / Q < Q ^ k := by
            rw [pow_succ'] at hXk
            exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 240)).mpr (by simpa only [Nat.mul_comm] using hXk)
          have hX'ge : ∀ r < k, B ≤ lane 240 r (X / Q) := by
            intro r hr
            have h := hkge (r + 1) (by omega)
            rwa [lane_240_succ] at h
          have hih := ihk (X / Q) hX'_lt hX'ge
          rw [packed_one_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          have hq : Q * (Ap2PowMomentLaw.packed 240 k (fun _ => 1) * B) ≤ Q * (X / Q) := Nat.mul_le_mul_left Q hih
          have hsum := Nat.add_le_add hX0 hq
          dsimp only [Q] at hsum
          rwa [← hX_eq] at hsum
      exact this len P' hP'_lt hge'
    have hdiff_eq : P - Ap2PowMomentLaw.packed 240 (len + 1) (fun _ => 1) * B = (p0 - B) + Q * (P' - bias') := by
      rw [hP_eq, hbias_eq]
      exact sub_add_mul_eq hB_le_p0 hbias'_le
    rw [hdiff_eq]
    cases m with
    | zero =>
      unfold lane
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      have hp0_lt_Q : p0 - B < Q := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos 240))
      rw [Nat.mul_comm Q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp0_lt_Q]
    | succ m' =>
      have hp0_lt_Q : p0 - B < 2 ^ 240 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos 240))
      have hl_lhs : lane 240 (m' + 1) ((p0 - B) + Q * (P' - bias')) = lane 240 m' (P' - bias') := by
        rw [lane_240_succ, Nat.mul_comm Q, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 240),
          Nat.div_eq_of_lt hp0_lt_Q, Nat.zero_add]
      rw [hl_lhs, lane_240_succ]
      exact lane_sub_packed_ones B hB len P' hP'_lt hge' m' (by omega)

theorem swar_le_of_mask :
    ∀ (len a b : ℕ),
      a < (2 ^ 240) ^ len → b < (2 ^ 240) ^ len →
      (∀ m < len, lane 240 m a < 2 ^ 239) →
      (∀ m < len, lane 240 m b < 2 ^ 239) →
      Nat.land (a + Nat.shiftLeft (Ap2PowMomentLaw.packed 240 len (fun _ => 1)) 239 - b)
        (Nat.shiftLeft (Ap2PowMomentLaw.packed 240 len (fun _ => 1)) 239) =
        Nat.shiftLeft (Ap2PowMomentLaw.packed 240 len (fun _ => 1)) 239 →
      ∀ m < len, lane 240 m b ≤ lane 240 m a
  | 0, _, _, _, _, _, _, _, m, hm => by omega
  | len + 1, a, b, ha_lt, hb_lt, ha_b, hb_b, hmask, m, hm => by
    set gMask := Nat.shiftLeft (Ap2PowMomentLaw.packed 240 (len + 1) (fun _ => 1)) 239
    set Q := 2 ^ 240
    set G := 2 ^ 239
    set a0 := a % Q
    set a' := a / Q
    set b0 := b % Q
    set b' := b / Q
    have ha_eq : a = a0 + Q * a' := by dsimp only [a0, a']; rw [Nat.add_comm, Nat.div_add_mod]
    have hb_eq : b = b0 + Q * b' := by dsimp only [b0, b']; rw [Nat.add_comm, Nat.div_add_mod]
    have ha'_lt : a' < Q ^ len := by
      rw [pow_succ'] at ha_lt
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 240)).mpr (by simpa only [Nat.mul_comm] using ha_lt)
    have hb'_lt : b' < Q ^ len := by
      rw [pow_succ'] at hb_lt
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 240)).mpr (by simpa only [Nat.mul_comm] using hb_lt)
    have ha0_eq : lane 240 0 a = a0 := by unfold lane; simp [a0, Q]
    have hb0_eq : lane 240 0 b = b0 := by unfold lane; simp [b0, Q]
    have ha0_lt : a0 < G := ha0_eq ▸ ha_b 0 (by omega)
    have hb0_lt : b0 < G := hb0_eq ▸ hb_b 0 (by omega)
    set ones' := Ap2PowMomentLaw.packed 240 len (fun _ => 1)
    set gMask' := Nat.shiftLeft ones' 239
    have hgMask_eq : gMask = G + Q * gMask' := by
      dsimp only [gMask, gMask', ones', G, Q]
      rw [nat_shl_eq, nat_shl_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, packed_one_succ]; ring
    have hb_le_ag : b ≤ a + gMask := by
      by_contra hlt
      have h0 : a + gMask - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hlt)
      rw [h0, nat_land_eq, Nat.zero_and] at hmask
      have hgpos : 0 < gMask := by
        rw [hgMask_eq]; exact Nat.add_pos_left (Nat.two_pow_pos 239) _
      omega
    have hG_add : G + G = Q := by dsimp only [G, Q]; rw [← two_mul, ← pow_succ']
    have ha0_Q : a0 + G < Q := hG_add ▸ Nat.add_lt_add_right ha0_lt G
    have hb'_le : b' ≤ a' + gMask' := by
      refine div_le_of_mod_lt (p0 := a0 + G) (B := b0) (Q := Q) (P' := a' + gMask') (bias' := b') ?_ ha0_Q
      rw [← hb_eq]
      calc b ≤ a + gMask := hb_le_ag
        _ = (a0 + G) + Q * (a' + gMask') := by rw [ha_eq, hgMask_eq]; ring
    have hrem0 : a0 + G - b0 < Q := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha0_Q
    have hdiff_eq : a + gMask - b = (a0 + G - b0) + Q * (a' + gMask' - b') := by
      rw [ha_eq, hb_eq, hgMask_eq,
        show (a0 + Q * a') + (G + Q * gMask') = (a0 + G) + Q * (a' + gMask') by ring]
      exact sub_add_mul_eq (hb0_lt.le.trans (Nat.le_add_left _ _)) hb'_le
    rw [nat_land_eq] at hmask
    have hbit0 : ((a + gMask - b) &&& gMask).testBit 239 = gMask.testBit 239 := by rw [hmask]
    have hgbit : gMask.testBit 239 = true := by
      rw [hgMask_eq]
      dsimp only [Q]
      rw [testBit_add_mul_two_pow_lt (by decide : 239 < 240)]
      have hG_sh : G = 1 <<< 239 := by dsimp only [G]; rw [Nat.one_shiftLeft]
      rw [hG_sh, Nat.testBit_shiftLeft]; decide
    have hdiffbit : (a + gMask - b).testBit 239 = true := by
      rw [Nat.testBit_and, hgbit, Bool.and_true] at hbit0
      exact hbit0
    have hrem0_bit : (a0 + G - b0).testBit 239 = true := by
      rw [hdiff_eq] at hdiffbit
      dsimp only [Q] at hdiffbit
      rwa [testBit_add_mul_two_pow_lt (by decide : 239 < 240)] at hdiffbit
    have hb0_le_a0 : b0 ≤ a0 := by
      by_contra hlt
      have hlt' : a0 + G - b0 < G := sub_lt_of_lt (Nat.lt_of_not_ge hlt) hb0_lt.le
      have hf : (a0 + G - b0).testBit 239 = false := Nat.testBit_lt_two_pow hlt'
      have hne : (true : Bool) ≠ false := by decide
      exact hne (hrem0_bit.symm.trans hf)
    cases m with
    | zero => rw [ha0_eq, hb0_eq]; exact hb0_le_a0
    | succ m' =>
      have hmask' : Nat.land (a' + gMask' - b') gMask' = gMask' := by
        rw [nat_land_eq]
        apply Nat.eq_of_testBit_eq
        intro j
        have hbit := congrArg (fun z : ℕ => z.testBit (240 + j)) hmask
        rw [Nat.testBit_and] at hbit ⊢
        have h1 : (a + gMask - b).testBit (240 + j) = (a' + gMask' - b').testBit j := by
          rw [hdiff_eq]; dsimp only [Q]
          simpa using testBit_add_mul_two_pow_ge hrem0 (by omega : 240 ≤ 240 + j)
        have h2 : gMask.testBit (240 + j) = gMask'.testBit j := by
          rw [hgMask_eq]; dsimp only [Q]
          simpa using testBit_add_mul_two_pow_ge (by dsimp only [G]; decide : G < 2 ^ 240) (by omega : 240 ≤ 240 + j)
        rw [h1, h2] at hbit
        exact hbit
      have ha'_b : ∀ r < len, lane 240 r a' < G := by
        intro r hr
        have h := ha_b (r + 1) (by omega)
        rwa [lane_240_succ] at h
      have hb'_b : ∀ r < len, lane 240 r b' < G := by
        intro r hr
        have h := hb_b (r + 1) (by omega)
        rwa [lane_240_succ] at h
      rw [lane_240_succ, lane_240_succ]
      exact swar_le_of_mask len a' b' ha'_lt hb'_lt ha'_b hb'_b hmask' m' (by omega)

theorem stepBin_mod16 :
    ∀ k ≤ 4, (2 ^ k * JStart k) % 16 = 0 ∧ (2 ^ k * ws k) % 16 = 0 := by
  decide

theorem cLo_nat_eq {k x j : ℕ} {r : Reg} (hk : k ≤ 4) (hj : 4194304 ≤ j) :
    let kc := mkKConsts k
    let rf := mkRegFast kc.h840 kc.f840d kc.f840_11 r
    rf.valid = true →
    let a := j - 4194304
    let cLoP : ℕ := match rf.ilNn with | true => kc.shift120H + rf.hIl * (x * a) | false => kc.shift120H
    let cLoN : ℕ := rf.hConstHi + rf.fNz * (j + 1) +
      (match rf.ilNn with | true => 0 | false => rf.hIl * (x * (a + 1)))
    (cLoP : ℤ) - (cLoN : ℤ) =
      840 * (phiWheel : ℤ) * (centerUse capB x j jbCapB r).lo -
        840 * (fac (4 * 2 ^ k) : ℤ) * (r.nz : ℤ) * (dValK k : ℤ) * ((j : ℤ) + 1) := by
  intro kc rf hval a cLoP cLoN
  have hval' : 0 ≤ (cConstBox r).lo + shift120 ∧ 0 ≤ (cConstBox r).hi + shift120 := of_decide_eq_true hval
  have hhi_to : (((cConstBox r).hi + shift120).toNat : ℤ) = (cConstBox r).hi + shift120 := Int.toNat_of_nonneg hval'.2
  have hj_cast : ((a : ℕ) : ℤ) = (j : ℤ) - 4194304 := by
    dsimp only [a]; rw [Int.ofNat_sub hj]; simp only [Nat.cast_ofNat]
  have hsh120 : (shift120 : ℤ) = 2 ^ 120 := rfl
  have hk_sh : 1 <<< k = 2 ^ k := Nat.one_shiftLeft k
  have hk_h840 : kc.h840 = 840 * phiWheel := rfl
  have hk_f840d : kc.f840d = 840 * fac (4 * 2 ^ k) * dValK k := by
    dsimp [kc, mkKConsts]; rw [hk_sh]
  have hk_shH : kc.shift120H = (840 * phiWheel) * 2 ^ 120 := by
    dsimp [kc, mkKConsts]; rw [Nat.shiftLeft_eq]
  have hcenter_lo : (centerUse capB x j jbCapB r).lo =
      (x : ℤ) * (if 0 ≤ r.il then r.il * ((j : ℤ) - 4194304) else r.il * ((j : ℤ) - 4194304 + 1)) - (cConstBox r).hi := by
    dsimp only [centerUse, cConstBox, lbConst, Ap2PowBoxes.sub, Ap2PowBoxes.add, Ap2PowBoxes.neg,
      Ap2PowBoxes.point, Ap2PowBoxes.posProd]
    have hxnn : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
    simp only [Ap2PowBoxes.times, if_pos hxnn]
    split_ifs with hril <;> simp <;> ring
  rw [hcenter_lo]
  dsimp only [cLoP, cLoN]
  by_cases hril : 0 ≤ r.il
  · have hnn : rf.ilNn = true := decide_eq_true hril
    have hril_eq : (r.il.natAbs : ℤ) = r.il := Int.natAbs_of_nonneg hril
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, Nat.add_zero, hnn, if_pos hril]
    rw [hk_shH, hk_h840, hk_f840d]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hhi_to, hsh120, hril_eq, hj_cast]
    ring
  · have hnn : rf.ilNn = false := decide_eq_false hril
    have hril_lt : r.il < 0 := Int.lt_of_not_ge hril
    have hril_pos : (r.il.natAbs : ℤ) = -r.il := by omega
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, hnn, if_neg hril]
    rw [hk_shH, hk_h840, hk_f840d]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hhi_to, hsh120, hril_pos, hj_cast]
    ring

theorem cHi_nat_eq {k x j : ℕ} {r : Reg} (hk : k ≤ 4) (hj : 4194304 ≤ j) :
    let kc := mkKConsts k
    let rf := mkRegFast kc.h840 kc.f840d kc.f840_11 r
    rf.valid = true →
    let a := j - 4194304
    let cHiP : ℕ := kc.shift120H + rf.fNz11 * (j + 1) +
      (match rf.iuNn with | true => rf.hIu * (x * (a + 1)) | false => 0)
    let cHiN : ℕ := match rf.iuNn with | true => rf.hConstLo | false => rf.hConstLo + rf.hIu * (x * a)
    (cHiP : ℤ) - (cHiN : ℤ) =
      840 * (phiWheel : ℤ) * (centerUse capB x j jbCapB r).hi +
        840 * (fac (4 * 2 ^ k) : ℤ) * ((r.nz : ℤ) * (dValK k : ℤ) + 11) * ((j : ℤ) + 1) := by
  intro kc rf hval a cHiP cHiN
  have hval' : 0 ≤ (cConstBox r).lo + shift120 ∧ 0 ≤ (cConstBox r).hi + shift120 := of_decide_eq_true hval
  have hlo_to : (((cConstBox r).lo + shift120).toNat : ℤ) = (cConstBox r).lo + shift120 := Int.toNat_of_nonneg hval'.1
  have hj_cast : ((a : ℕ) : ℤ) = (j : ℤ) - 4194304 := by
    dsimp only [a]; rw [Int.ofNat_sub hj]; simp only [Nat.cast_ofNat]
  have hsh120 : (shift120 : ℤ) = 2 ^ 120 := rfl
  have hk_sh : 1 <<< k = 2 ^ k := Nat.one_shiftLeft k
  have hk_h840 : kc.h840 = 840 * phiWheel := rfl
  have hk_f840d : kc.f840d = 840 * fac (4 * 2 ^ k) * dValK k := by
    dsimp [kc, mkKConsts]; rw [hk_sh]
  have hk_f840_11 : kc.f840_11 = 840 * fac (4 * 2 ^ k) * 11 := by
    dsimp [kc, mkKConsts]; rw [hk_sh]
  have hk_shH : kc.shift120H = (840 * phiWheel) * 2 ^ 120 := by
    dsimp [kc, mkKConsts]; rw [Nat.shiftLeft_eq]
  have hcenter_hi : (centerUse capB x j jbCapB r).hi =
      (x : ℤ) * (if 0 ≤ r.iu then r.iu * ((j : ℤ) - 4194304 + 1) else r.iu * ((j : ℤ) - 4194304)) - (cConstBox r).lo := by
    dsimp only [centerUse, cConstBox, lbConst, Ap2PowBoxes.sub, Ap2PowBoxes.add, Ap2PowBoxes.neg,
      Ap2PowBoxes.point, Ap2PowBoxes.posProd]
    have hxnn : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
    simp only [Ap2PowBoxes.times, if_pos hxnn]
    split_ifs with hriu <;> simp <;> ring
  rw [hcenter_hi]
  dsimp only [cHiP, cHiN]
  by_cases hriu : 0 ≤ r.iu
  · have hnn : rf.iuNn = true := decide_eq_true hriu
    have hriu_eq : (r.iu.natAbs : ℤ) = r.iu := Int.natAbs_of_nonneg hriu
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, Nat.add_zero, hnn, if_pos hriu]
    rw [hk_shH, hk_h840, hk_f840d, hk_f840_11]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hlo_to, hsh120, hriu_eq, hj_cast]
    ring
  · have hnn : rf.iuNn = false := decide_eq_false hriu
    have hriu_lt : r.iu < 0 := Int.lt_of_not_ge hriu
    have hriu_pos : (r.iu.natAbs : ℤ) = -r.iu := by omega
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, hnn, if_neg hriu]
    rw [hk_shH, hk_h840, hk_f840d, hk_f840_11]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hlo_to, hsh120, hriu_pos, hj_cast]
    ring

theorem cLo_nat_free {k x j : ℕ} {r : Reg} (hj : 4194304 ≤ j)
    {h840 f840d f840_11 shift120H : ℕ}
    (hh840 : h840 = 840 * phiWheel) (hf840d : f840d = 840 * fac (4 * 2 ^ k) * dValK k)
    (hsh120H : shift120H = (840 * phiWheel) <<< 120) :
    let rf := mkRegFast h840 f840d f840_11 r
    rf.valid = true →
    let a := j - 4194304
    let cLoP : ℕ := match rf.ilNn with | true => shift120H + rf.hIl * (x * a) | false => shift120H
    let cLoN : ℕ := rf.hConstHi + rf.fNz * (j + 1) +
      (match rf.ilNn with | true => 0 | false => rf.hIl * (x * (a + 1)))
    (cLoP : ℤ) - (cLoN : ℤ) =
      840 * (phiWheel : ℤ) * (centerUse capB x j jbCapB r).lo -
        840 * (fac (4 * 2 ^ k) : ℤ) * (r.nz : ℤ) * (dValK k : ℤ) * ((j : ℤ) + 1) := by
  intro rf hval a cLoP cLoN
  have hval' : 0 ≤ (cConstBox r).lo + shift120 ∧ 0 ≤ (cConstBox r).hi + shift120 := of_decide_eq_true hval
  have hhi_to : (((cConstBox r).hi + shift120).toNat : ℤ) = (cConstBox r).hi + shift120 := Int.toNat_of_nonneg hval'.2
  have hj_cast : ((a : ℕ) : ℤ) = (j : ℤ) - 4194304 := by
    dsimp only [a]; rw [Int.ofNat_sub hj]; simp only [Nat.cast_ofNat]
  have hsh120 : (shift120 : ℤ) = 2 ^ 120 := rfl
  have hk_shH : shift120H = (840 * phiWheel) * 2 ^ 120 := by rw [hsh120H, Nat.shiftLeft_eq]
  have hcenter_lo : (centerUse capB x j jbCapB r).lo =
      (x : ℤ) * (if 0 ≤ r.il then r.il * ((j : ℤ) - 4194304) else r.il * ((j : ℤ) - 4194304 + 1)) - (cConstBox r).hi := by
    dsimp only [centerUse, cConstBox, lbConst, Ap2PowBoxes.sub, Ap2PowBoxes.add, Ap2PowBoxes.neg,
      Ap2PowBoxes.point, Ap2PowBoxes.posProd]
    have hxnn : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
    simp only [Ap2PowBoxes.times, if_pos hxnn]
    split_ifs with hril <;> simp <;> ring
  rw [hcenter_lo]
  dsimp only [cLoP, cLoN]
  by_cases hril : 0 ≤ r.il
  · have hnn : rf.ilNn = true := decide_eq_true hril
    have hril_eq : (r.il.natAbs : ℤ) = r.il := Int.natAbs_of_nonneg hril
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, Nat.add_zero, hnn, if_pos hril]
    rw [hk_shH, hh840, hf840d]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hhi_to, hsh120, hril_eq, hj_cast]; ring
  · have hnn : rf.ilNn = false := decide_eq_false hril
    have hril_lt : r.il < 0 := Int.lt_of_not_ge hril
    have hril_pos : (r.il.natAbs : ℤ) = -r.il := by omega
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, hnn, if_neg hril]
    rw [hk_shH, hh840, hf840d]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hhi_to, hsh120, hril_pos, hj_cast]; ring



end Ap2PowWalk
end

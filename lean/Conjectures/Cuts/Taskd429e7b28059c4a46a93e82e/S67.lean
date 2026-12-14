import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 67, R = 24090. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q67

noncomputable section

def seed : Nat := 1461521860269172971050112445265713855512411044621

def us : List Nat := [
  0, 34, 35, 37, 41, 49, 65, 30, 27, 21, 9, 52, 4, 42, 51, 2,
  38, 43, 53, 6, 46, 59, 18, 3, 40, 47, 61, 22, 11, 56, 12, 58,
  16, 66, 32, 31, 29, 25, 17, 1, 36, 39, 45, 57, 14, 62, 24, 15,
  64, 28, 23, 13, 60, 20, 7, 48, 63, 26, 19, 5, 44, 55, 10, 54,
  8, 50]

def rs : List (Nat × Nat) := [
  (127, 13), (45, 12), (1, 10), (1, 7), (2, 6), (6, 3)]

def cfg : Pilot.SegP.Cfg := [
  (33, 29, 9, 1, 0, [
    (0, 0, false), (66, 0, false), (34, 1, false), (32, 1, false), (35, 2, false), (31, 2, false),
    (37, 3, false), (29, 3, false), (41, 4, false), (25, 4, false), (49, 5, false), (17, 5, false),
    (65, 6, false), (1, 6, false), (30, 7, false), (36, 7, false), (27, 8, false), (39, 8, false),
    (21, 9, false), (45, 9, false), (9, 10, false), (57, 10, false), (52, 11, false), (14, 11, false),
    (4, 12, false), (62, 12, false), (42, 13, false), (24, 13, false), (51, 14, false), (15, 14, false),
    (2, 15, false), (64, 15, false), (38, 16, false), (28, 16, false), (43, 17, false), (23, 17, false),
    (53, 18, false), (13, 18, false), (6, 19, false), (60, 19, false), (46, 20, false), (20, 20, false),
    (59, 21, false), (7, 21, false), (18, 22, false), (48, 22, false), (3, 23, false), (63, 23, false),
    (40, 24, false), (26, 24, false), (47, 25, false), (19, 25, false), (61, 26, false), (5, 26, false),
    (22, 27, false), (44, 27, false), (11, 28, false), (55, 28, false), (56, 29, false), (10, 29, false),
    (12, 30, false), (54, 30, false), (58, 31, false), (8, 31, false), (16, 32, false), (50, 32, false)]),
  (33, 27, 9, 0, 1, [
    (0, 0, false), (66, 0, true), (34, 1, false), (32, 1, true), (35, 2, false), (31, 2, true),
    (37, 3, false), (29, 3, true), (41, 4, false), (25, 4, true), (49, 5, false), (17, 5, true),
    (65, 6, false), (1, 6, true), (30, 7, false), (36, 7, true), (27, 8, false), (39, 8, true),
    (21, 9, false), (45, 9, true), (9, 10, false), (57, 10, true), (52, 11, false), (14, 11, true),
    (4, 12, false), (62, 12, true), (42, 13, false), (24, 13, true), (51, 14, false), (15, 14, true),
    (2, 15, false), (64, 15, true), (38, 16, false), (28, 16, true), (43, 17, false), (23, 17, true),
    (53, 18, false), (13, 18, true), (6, 19, false), (60, 19, true), (46, 20, false), (20, 20, true),
    (59, 21, false), (7, 21, true), (18, 22, false), (48, 22, true), (3, 23, false), (63, 23, true),
    (40, 24, false), (26, 24, true), (47, 25, false), (19, 25, true), (61, 26, false), (5, 26, true),
    (22, 27, false), (44, 27, true), (11, 28, false), (55, 28, true), (56, 29, false), (10, 29, true),
    (12, 30, false), (54, 30, true), (58, 31, false), (8, 31, true), (16, 32, false), (50, 32, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 67 seed 1000000001 90607 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 1848 h v

end

end Pilot.Q67

namespace Pilot.S67
open Pilot.Q67

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,271821,?_,?_⟩, ⟨13,0,0,280012,?_,?_⟩, ⟨13,0,0,288203,?_,?_⟩, ⟨13,0,0,296394,?_,?_⟩,
    ⟨13,0,0,304585,?_,?_⟩, ⟨13,0,0,312776,?_,?_⟩, ⟨13,0,0,320967,?_,?_⟩, ⟨13,0,0,329158,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,337349,?_,?_⟩, ⟨13,0,0,345540,?_,?_⟩, ⟨13,0,0,353731,?_,?_⟩, ⟨13,0,0,361922,?_,?_⟩,
    ⟨13,0,0,370113,?_,?_⟩, ⟨13,0,0,378304,?_,?_⟩, ⟨13,0,0,386495,?_,?_⟩, ⟨13,0,0,394686,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,402877,?_,?_⟩, ⟨13,0,0,411068,?_,?_⟩, ⟨13,0,0,419259,?_,?_⟩, ⟨13,0,0,427450,?_,?_⟩,
    ⟨13,0,0,435641,?_,?_⟩, ⟨13,0,0,443832,?_,?_⟩, ⟨13,0,0,452023,?_,?_⟩, ⟨13,0,0,460214,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,468405,?_,?_⟩, ⟨13,0,0,476596,?_,?_⟩, ⟨13,0,0,484787,?_,?_⟩, ⟨13,0,0,492978,?_,?_⟩,
    ⟨13,0,0,501169,?_,?_⟩, ⟨13,0,0,509360,?_,?_⟩, ⟨13,0,0,517551,?_,?_⟩, ⟨13,0,0,525742,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,533933,?_,?_⟩, ⟨13,0,0,542124,?_,?_⟩, ⟨13,0,0,550315,?_,?_⟩, ⟨13,0,0,558506,?_,?_⟩,
    ⟨13,0,0,566697,?_,?_⟩, ⟨13,0,0,574888,?_,?_⟩, ⟨13,0,0,583079,?_,?_⟩, ⟨13,0,0,591270,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,599461,?_,?_⟩, ⟨13,0,0,607652,?_,?_⟩, ⟨13,0,0,615843,?_,?_⟩, ⟨13,0,0,624034,?_,?_⟩,
    ⟨13,0,0,632225,?_,?_⟩, ⟨13,0,0,640416,?_,?_⟩, ⟨13,0,0,648607,?_,?_⟩, ⟨13,0,0,656798,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,664989,?_,?_⟩, ⟨13,0,0,673180,?_,?_⟩, ⟨13,0,0,681371,?_,?_⟩, ⟨13,0,0,689562,?_,?_⟩,
    ⟨13,0,0,697753,?_,?_⟩, ⟨13,0,0,705944,?_,?_⟩, ⟨13,0,0,714135,?_,?_⟩, ⟨13,0,0,722326,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,730517,?_,?_⟩, ⟨13,0,0,738708,?_,?_⟩, ⟨13,0,0,746899,?_,?_⟩, ⟨13,0,0,755090,?_,?_⟩,
    ⟨13,0,0,763281,?_,?_⟩, ⟨13,0,0,771472,?_,?_⟩, ⟨13,0,0,779663,?_,?_⟩, ⟨13,0,0,787854,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,796045,?_,?_⟩, ⟨13,0,0,804236,?_,?_⟩, ⟨13,0,0,812427,?_,?_⟩, ⟨13,0,0,820618,?_,?_⟩,
    ⟨13,0,0,828809,?_,?_⟩, ⟨13,0,0,837000,?_,?_⟩, ⟨13,0,0,845191,?_,?_⟩, ⟨13,0,0,853382,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,861573,?_,?_⟩, ⟨13,0,0,869764,?_,?_⟩, ⟨13,0,0,877955,?_,?_⟩, ⟨13,0,0,886146,?_,?_⟩,
    ⟨13,0,0,894337,?_,?_⟩, ⟨13,0,0,902528,?_,?_⟩, ⟨13,0,0,910719,?_,?_⟩, ⟨13,0,0,918910,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,927101,?_,?_⟩, ⟨13,0,0,935292,?_,?_⟩, ⟨13,0,0,943483,?_,?_⟩, ⟨13,0,0,951674,?_,?_⟩,
    ⟨13,0,0,959865,?_,?_⟩, ⟨13,0,0,968056,?_,?_⟩, ⟨13,0,0,976247,?_,?_⟩, ⟨13,0,0,984438,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,992629,?_,?_⟩, ⟨13,0,0,1000820,?_,?_⟩, ⟨13,0,0,1009011,?_,?_⟩, ⟨13,0,0,1017202,?_,?_⟩,
    ⟨13,0,0,1025393,?_,?_⟩, ⟨13,0,0,1033584,?_,?_⟩, ⟨13,0,0,1041775,?_,?_⟩, ⟨13,0,0,1049966,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1058157,?_,?_⟩, ⟨13,0,0,1066348,?_,?_⟩, ⟨13,0,0,1074539,?_,?_⟩, ⟨13,0,0,1082730,?_,?_⟩,
    ⟨13,0,0,1090921,?_,?_⟩, ⟨13,0,0,1099112,?_,?_⟩, ⟨13,0,0,1107303,?_,?_⟩, ⟨13,0,0,1115494,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1123685,?_,?_⟩, ⟨13,0,0,1131876,?_,?_⟩, ⟨13,0,0,1140067,?_,?_⟩, ⟨13,0,0,1148258,?_,?_⟩,
    ⟨13,1,0,1156449,?_,?_⟩, ⟨13,1,1,1164640,?_,?_⟩, ⟨13,1,1,1172831,?_,?_⟩, ⟨13,1,1,1181022,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,1,1,1189213,?_,?_⟩, ⟨13,1,1,1197404,?_,?_⟩, ⟨13,2,1,1205595,?_,?_⟩, ⟨13,2,2,1213786,?_,?_⟩,
    ⟨13,2,2,1221977,?_,?_⟩, ⟨13,2,2,1230168,?_,?_⟩, ⟨13,2,2,1238359,?_,?_⟩, ⟨13,2,3,1246550,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,3,3,1254741,?_,?_⟩, ⟨13,3,4,1262932,?_,?_⟩, ⟨13,3,4,1271123,?_,?_⟩, ⟨13,3,5,1279314,?_,?_⟩,
    ⟨13,3,5,1287505,?_,?_⟩, ⟨13,3,6,1295696,?_,?_⟩, ⟨13,3,7,1303887,?_,?_⟩, ⟨12,4,7,1312078,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b128 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,8,1316173,?_,?_⟩, ⟨12,4,8,1320268,?_,?_⟩, ⟨12,4,9,1324363,?_,?_⟩, ⟨12,4,9,1328458,?_,?_⟩,
    ⟨12,4,10,1332553,?_,?_⟩, ⟨12,4,11,1336648,?_,?_⟩, ⟨12,4,11,1340743,?_,?_⟩, ⟨12,4,12,1344838,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b136 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,13,1348933,?_,?_⟩, ⟨12,4,13,1353028,?_,?_⟩, ⟨12,4,14,1357123,?_,?_⟩, ⟨12,5,15,1361218,?_,?_⟩,
    ⟨12,5,16,1365313,?_,?_⟩, ⟨12,5,17,1369408,?_,?_⟩, ⟨12,5,18,1373503,?_,?_⟩, ⟨12,5,19,1377598,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b144 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,20,1381693,?_,?_⟩, ⟨12,5,21,1385788,?_,?_⟩, ⟨12,5,23,1389883,?_,?_⟩, ⟨12,5,24,1393978,?_,?_⟩,
    ⟨12,5,26,1398073,?_,?_⟩, ⟨12,5,27,1402168,?_,?_⟩, ⟨12,5,29,1406263,?_,?_⟩, ⟨12,6,30,1410358,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b152 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,32,1414453,?_,?_⟩, ⟨12,6,34,1418548,?_,?_⟩, ⟨12,6,36,1422643,?_,?_⟩, ⟨12,6,38,1426738,?_,?_⟩,
    ⟨12,6,40,1430833,?_,?_⟩, ⟨12,6,43,1434928,?_,?_⟩, ⟨12,6,45,1439023,?_,?_⟩, ⟨12,6,48,1443118,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b160 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,51,1447213,?_,?_⟩, ⟨12,6,54,1451308,?_,?_⟩, ⟨12,6,57,1455403,?_,?_⟩, ⟨12,7,60,1459498,?_,?_⟩,
    ⟨12,7,64,1463593,?_,?_⟩, ⟨12,7,64,1467688,?_,?_⟩, ⟨12,7,64,1471783,?_,?_⟩, ⟨12,7,64,1475878,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b168 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,64,1479973,?_,?_⟩, ⟨12,7,64,1484068,?_,?_⟩, ⟨12,7,64,1488163,?_,?_⟩, ⟨12,7,64,1492258,?_,?_⟩,
    ⟨10,7,64,1496353,?_,?_⟩, ⟨7,7,64,1497376,?_,?_⟩, ⟨6,7,64,1497503,?_,?_⟩, ⟨6,7,64,1497566,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b176 : List (Pilot.SegBox sg) := by
  refine [
    ⟨3,7,64,1497629,?_,?_⟩, ⟨3,7,64,1497636,?_,?_⟩, ⟨3,7,64,1497643,?_,?_⟩, ⟨3,7,64,1497650,?_,?_⟩,
    ⟨3,7,64,1497657,?_,?_⟩, ⟨3,7,44,1497664,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s67 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120, b128, b136, b144, b152, b160, b168, b176].flatten

def l67 : List Nat := s67.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok67 : s67.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S67

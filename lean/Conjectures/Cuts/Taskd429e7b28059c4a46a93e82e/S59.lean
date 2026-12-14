import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 59, R = 27415. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q59

noncomputable section

def seed : Nat := 1461519407536051139635672601981192575181231781439

def us : List Nat := [
  0, 30, 31, 33, 37, 45, 2, 34, 39, 49, 10, 50, 12, 54, 20, 11,
  52, 16, 3, 36, 43, 57, 26, 23, 17, 5, 40, 51, 14, 58, 28, 27,
  25, 21, 13, 56, 24, 19, 9, 48, 8, 46, 4, 38, 47, 6, 42, 55,
  22, 15, 1, 32, 35, 41, 53, 18, 7, 44]

def rs : List (Nat × Nat) := [
  (144, 13), (52, 12), (1, 11), (1, 9), (2, 4), (2, 3)]

def cfg : Pilot.SegP.Cfg := [
  (29, 29, 9, 1, 0, [
    (0, 0, false), (58, 0, false), (30, 1, false), (28, 1, false), (31, 2, false), (27, 2, false),
    (33, 3, false), (25, 3, false), (37, 4, false), (21, 4, false), (45, 5, false), (13, 5, false),
    (2, 6, false), (56, 6, false), (34, 7, false), (24, 7, false), (39, 8, false), (19, 8, false),
    (49, 9, false), (9, 9, false), (10, 10, false), (48, 10, false), (50, 11, false), (8, 11, false),
    (12, 12, false), (46, 12, false), (54, 13, false), (4, 13, false), (20, 14, false), (38, 14, false),
    (11, 15, false), (47, 15, false), (52, 16, false), (6, 16, false), (16, 17, false), (42, 17, false),
    (3, 18, false), (55, 18, false), (36, 19, false), (22, 19, false), (43, 20, false), (15, 20, false),
    (57, 21, false), (1, 21, false), (26, 22, false), (32, 22, false), (23, 23, false), (35, 23, false),
    (17, 24, false), (41, 24, false), (5, 25, false), (53, 25, false), (40, 26, false), (18, 26, false),
    (51, 27, false), (7, 27, false), (14, 28, false), (44, 28, false)]),
  (29, 27, 9, 0, 1, [
    (0, 0, false), (58, 0, true), (30, 1, false), (28, 1, true), (31, 2, false), (27, 2, true),
    (33, 3, false), (25, 3, true), (37, 4, false), (21, 4, true), (45, 5, false), (13, 5, true),
    (2, 6, false), (56, 6, true), (34, 7, false), (24, 7, true), (39, 8, false), (19, 8, true),
    (49, 9, false), (9, 9, true), (10, 10, false), (48, 10, true), (50, 11, false), (8, 11, true),
    (12, 12, false), (46, 12, true), (54, 13, false), (4, 13, true), (20, 14, false), (38, 14, true),
    (11, 15, false), (47, 15, true), (52, 16, false), (6, 16, true), (16, 17, false), (42, 17, true),
    (3, 18, false), (55, 18, true), (36, 19, false), (22, 19, true), (43, 20, false), (15, 20, true),
    (57, 21, false), (1, 21, true), (26, 22, false), (32, 22, true), (23, 23, false), (35, 23, true),
    (17, 24, false), (41, 24, true), (5, 25, false), (53, 25, true), (40, 26, false), (18, 26, true),
    (51, 27, false), (7, 27, true), (14, 28, false), (44, 28, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 59 seed 1000000001 103113 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 1624 h v

end

end Pilot.Q59

namespace Pilot.S59
open Pilot.Q59

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,309339,?_,?_⟩, ⟨13,0,0,317530,?_,?_⟩, ⟨13,0,0,325721,?_,?_⟩, ⟨13,0,0,333912,?_,?_⟩,
    ⟨13,0,0,342103,?_,?_⟩, ⟨13,0,0,350294,?_,?_⟩, ⟨13,0,0,358485,?_,?_⟩, ⟨13,0,0,366676,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,374867,?_,?_⟩, ⟨13,0,0,383058,?_,?_⟩, ⟨13,0,0,391249,?_,?_⟩, ⟨13,0,0,399440,?_,?_⟩,
    ⟨13,0,0,407631,?_,?_⟩, ⟨13,0,0,415822,?_,?_⟩, ⟨13,0,0,424013,?_,?_⟩, ⟨13,0,0,432204,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,440395,?_,?_⟩, ⟨13,0,0,448586,?_,?_⟩, ⟨13,0,0,456777,?_,?_⟩, ⟨13,0,0,464968,?_,?_⟩,
    ⟨13,0,0,473159,?_,?_⟩, ⟨13,0,0,481350,?_,?_⟩, ⟨13,0,0,489541,?_,?_⟩, ⟨13,0,0,497732,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,505923,?_,?_⟩, ⟨13,0,0,514114,?_,?_⟩, ⟨13,0,0,522305,?_,?_⟩, ⟨13,0,0,530496,?_,?_⟩,
    ⟨13,0,0,538687,?_,?_⟩, ⟨13,0,0,546878,?_,?_⟩, ⟨13,0,0,555069,?_,?_⟩, ⟨13,0,0,563260,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,571451,?_,?_⟩, ⟨13,0,0,579642,?_,?_⟩, ⟨13,0,0,587833,?_,?_⟩, ⟨13,0,0,596024,?_,?_⟩,
    ⟨13,0,0,604215,?_,?_⟩, ⟨13,0,0,612406,?_,?_⟩, ⟨13,0,0,620597,?_,?_⟩, ⟨13,0,0,628788,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,636979,?_,?_⟩, ⟨13,0,0,645170,?_,?_⟩, ⟨13,0,0,653361,?_,?_⟩, ⟨13,0,0,661552,?_,?_⟩,
    ⟨13,0,0,669743,?_,?_⟩, ⟨13,0,0,677934,?_,?_⟩, ⟨13,0,0,686125,?_,?_⟩, ⟨13,0,0,694316,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,702507,?_,?_⟩, ⟨13,0,0,710698,?_,?_⟩, ⟨13,0,0,718889,?_,?_⟩, ⟨13,0,0,727080,?_,?_⟩,
    ⟨13,0,0,735271,?_,?_⟩, ⟨13,0,0,743462,?_,?_⟩, ⟨13,0,0,751653,?_,?_⟩, ⟨13,0,0,759844,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,768035,?_,?_⟩, ⟨13,0,0,776226,?_,?_⟩, ⟨13,0,0,784417,?_,?_⟩, ⟨13,0,0,792608,?_,?_⟩,
    ⟨13,0,0,800799,?_,?_⟩, ⟨13,0,0,808990,?_,?_⟩, ⟨13,0,0,817181,?_,?_⟩, ⟨13,0,0,825372,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,833563,?_,?_⟩, ⟨13,0,0,841754,?_,?_⟩, ⟨13,0,0,849945,?_,?_⟩, ⟨13,0,0,858136,?_,?_⟩,
    ⟨13,0,0,866327,?_,?_⟩, ⟨13,0,0,874518,?_,?_⟩, ⟨13,0,0,882709,?_,?_⟩, ⟨13,0,0,890900,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,899091,?_,?_⟩, ⟨13,0,0,907282,?_,?_⟩, ⟨13,0,0,915473,?_,?_⟩, ⟨13,0,0,923664,?_,?_⟩,
    ⟨13,0,0,931855,?_,?_⟩, ⟨13,0,0,940046,?_,?_⟩, ⟨13,0,0,948237,?_,?_⟩, ⟨13,0,0,956428,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,964619,?_,?_⟩, ⟨13,0,0,972810,?_,?_⟩, ⟨13,0,0,981001,?_,?_⟩, ⟨13,0,0,989192,?_,?_⟩,
    ⟨13,0,0,997383,?_,?_⟩, ⟨13,0,0,1005574,?_,?_⟩, ⟨13,0,0,1013765,?_,?_⟩, ⟨13,0,0,1021956,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1030147,?_,?_⟩, ⟨13,0,0,1038338,?_,?_⟩, ⟨13,0,0,1046529,?_,?_⟩, ⟨13,0,0,1054720,?_,?_⟩,
    ⟨13,0,0,1062911,?_,?_⟩, ⟨13,0,0,1071102,?_,?_⟩, ⟨13,0,0,1079293,?_,?_⟩, ⟨13,0,0,1087484,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1095675,?_,?_⟩, ⟨13,0,0,1103866,?_,?_⟩, ⟨13,0,0,1112057,?_,?_⟩, ⟨13,0,0,1120248,?_,?_⟩,
    ⟨13,0,0,1128439,?_,?_⟩, ⟨13,0,0,1136630,?_,?_⟩, ⟨13,0,0,1144821,?_,?_⟩, ⟨13,0,0,1153012,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1161203,?_,?_⟩, ⟨13,0,0,1169394,?_,?_⟩, ⟨13,0,0,1177585,?_,?_⟩, ⟨13,0,0,1185776,?_,?_⟩,
    ⟨13,0,0,1193967,?_,?_⟩, ⟨13,0,0,1202158,?_,?_⟩, ⟨13,0,0,1210349,?_,?_⟩, ⟨13,0,0,1218540,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1226731,?_,?_⟩, ⟨13,0,0,1234922,?_,?_⟩, ⟨13,0,0,1243113,?_,?_⟩, ⟨13,0,0,1251304,?_,?_⟩,
    ⟨13,0,0,1259495,?_,?_⟩, ⟨13,0,0,1267686,?_,?_⟩, ⟨13,0,0,1275877,?_,?_⟩, ⟨13,0,0,1284068,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1292259,?_,?_⟩, ⟨13,0,0,1300450,?_,?_⟩, ⟨13,0,0,1308641,?_,?_⟩, ⟨13,1,0,1316832,?_,?_⟩,
    ⟨13,1,1,1325023,?_,?_⟩, ⟨13,1,1,1333214,?_,?_⟩, ⟨13,1,1,1341405,?_,?_⟩, ⟨13,1,1,1349596,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b128 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,1,1,1357787,?_,?_⟩, ⟨13,1,1,1365978,?_,?_⟩, ⟨13,2,1,1374169,?_,?_⟩, ⟨13,2,2,1382360,?_,?_⟩,
    ⟨13,2,2,1390551,?_,?_⟩, ⟨13,2,2,1398742,?_,?_⟩, ⟨13,2,2,1406933,?_,?_⟩, ⟨13,2,3,1415124,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b136 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,2,3,1423315,?_,?_⟩, ⟨13,3,3,1431506,?_,?_⟩, ⟨13,3,4,1439697,?_,?_⟩, ⟨13,3,4,1447888,?_,?_⟩,
    ⟨13,3,5,1456079,?_,?_⟩, ⟨13,3,5,1464270,?_,?_⟩, ⟨13,3,6,1472461,?_,?_⟩, ⟨13,3,6,1480652,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b144 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,3,7,1488843,?_,?_⟩, ⟨12,4,7,1492938,?_,?_⟩, ⟨12,4,8,1497033,?_,?_⟩, ⟨12,4,8,1501128,?_,?_⟩,
    ⟨12,4,9,1505223,?_,?_⟩, ⟨12,4,9,1509318,?_,?_⟩, ⟨12,4,10,1513413,?_,?_⟩, ⟨12,4,10,1517508,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b152 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,11,1521603,?_,?_⟩, ⟨12,4,11,1525698,?_,?_⟩, ⟨12,4,12,1529793,?_,?_⟩, ⟨12,4,12,1533888,?_,?_⟩,
    ⟨12,4,13,1537983,?_,?_⟩, ⟨12,4,14,1542078,?_,?_⟩, ⟨12,4,15,1546173,?_,?_⟩, ⟨12,5,15,1550268,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b160 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,16,1554363,?_,?_⟩, ⟨12,5,17,1558458,?_,?_⟩, ⟨12,5,18,1562553,?_,?_⟩, ⟨12,5,19,1566648,?_,?_⟩,
    ⟨12,5,20,1570743,?_,?_⟩, ⟨12,5,21,1574838,?_,?_⟩, ⟨12,5,22,1578933,?_,?_⟩, ⟨12,5,23,1583028,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b168 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,24,1587123,?_,?_⟩, ⟨12,5,26,1591218,?_,?_⟩, ⟨12,5,27,1595313,?_,?_⟩, ⟨12,5,28,1599408,?_,?_⟩,
    ⟨12,5,30,1603503,?_,?_⟩, ⟨12,6,31,1607598,?_,?_⟩, ⟨12,6,33,1611693,?_,?_⟩, ⟨12,6,35,1615788,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b176 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,36,1619883,?_,?_⟩, ⟨12,6,38,1623978,?_,?_⟩, ⟨12,6,40,1628073,?_,?_⟩, ⟨12,6,42,1632168,?_,?_⟩,
    ⟨12,6,45,1636263,?_,?_⟩, ⟨12,6,47,1640358,?_,?_⟩, ⟨12,6,49,1644453,?_,?_⟩, ⟨12,6,52,1648548,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b184 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,54,1652643,?_,?_⟩, ⟨12,6,57,1656738,?_,?_⟩, ⟨12,6,60,1660833,?_,?_⟩, ⟨12,7,63,1664928,?_,?_⟩,
    ⟨12,7,64,1669023,?_,?_⟩, ⟨12,7,64,1673118,?_,?_⟩, ⟨12,7,64,1677213,?_,?_⟩, ⟨12,7,64,1681308,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b192 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,64,1685403,?_,?_⟩, ⟨12,7,64,1689498,?_,?_⟩, ⟨12,7,64,1693593,?_,?_⟩, ⟨12,7,64,1697688,?_,?_⟩,
    ⟨11,7,64,1701783,?_,?_⟩, ⟨9,7,64,1703830,?_,?_⟩, ⟨4,7,64,1704341,?_,?_⟩, ⟨4,7,64,1704356,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b200 : List (Pilot.SegBox sg) := by
  refine [
    ⟨3,7,64,1704371,?_,?_⟩, ⟨3,7,64,1704378,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s59 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120, b128, b136, b144, b152, b160, b168, b176, b184,
  b192, b200].flatten

def l59 : List Nat := s59.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok59 : s59.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S59

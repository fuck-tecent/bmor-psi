import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 61, R = 26500. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q61

noncomputable section

def seed : Nat := 1461520021114918058332922769904629177540765696827

def us : List Nat := [
  0, 31, 32, 34, 38, 46, 1, 33, 36, 42, 54, 17, 4, 39, 48, 5,
  41, 52, 13, 57, 23, 16, 2, 35, 40, 50, 9, 49, 7, 45, 60, 29,
  28, 26, 22, 14, 59, 27, 24, 18, 6, 43, 56, 21, 12, 55, 19, 8,
  47, 3, 37, 44, 58, 25, 20, 10, 51, 11, 53, 15]

def rs : List (Nat × Nat) := [
  (139, 13), (51, 12), (1, 10), (1, 5), (2, 4), (1, 3)]

def cfg : Pilot.SegP.Cfg := [
  (30, 29, 9, 1, 0, [
    (0, 0, false), (60, 0, false), (31, 1, false), (29, 1, false), (32, 2, false), (28, 2, false),
    (34, 3, false), (26, 3, false), (38, 4, false), (22, 4, false), (46, 5, false), (14, 5, false),
    (1, 6, false), (59, 6, false), (33, 7, false), (27, 7, false), (36, 8, false), (24, 8, false),
    (42, 9, false), (18, 9, false), (54, 10, false), (6, 10, false), (17, 11, false), (43, 11, false),
    (4, 12, false), (56, 12, false), (39, 13, false), (21, 13, false), (48, 14, false), (12, 14, false),
    (5, 15, false), (55, 15, false), (41, 16, false), (19, 16, false), (52, 17, false), (8, 17, false),
    (13, 18, false), (47, 18, false), (57, 19, false), (3, 19, false), (23, 20, false), (37, 20, false),
    (16, 21, false), (44, 21, false), (2, 22, false), (58, 22, false), (35, 23, false), (25, 23, false),
    (40, 24, false), (20, 24, false), (50, 25, false), (10, 25, false), (9, 26, false), (51, 26, false),
    (49, 27, false), (11, 27, false), (7, 28, false), (53, 28, false), (45, 29, false), (15, 29, false)]),
  (30, 27, 9, 0, 1, [
    (0, 0, false), (60, 0, true), (31, 1, false), (29, 1, true), (32, 2, false), (28, 2, true),
    (34, 3, false), (26, 3, true), (38, 4, false), (22, 4, true), (46, 5, false), (14, 5, true),
    (1, 6, false), (59, 6, true), (33, 7, false), (27, 7, true), (36, 8, false), (24, 8, true),
    (42, 9, false), (18, 9, true), (54, 10, false), (6, 10, true), (17, 11, false), (43, 11, true),
    (4, 12, false), (56, 12, true), (39, 13, false), (21, 13, true), (48, 14, false), (12, 14, true),
    (5, 15, false), (55, 15, true), (41, 16, false), (19, 16, true), (52, 17, false), (8, 17, true),
    (13, 18, false), (47, 18, true), (57, 19, false), (3, 19, true), (23, 20, false), (37, 20, true),
    (16, 21, false), (44, 21, true), (2, 22, false), (58, 22, true), (35, 23, false), (25, 23, true),
    (40, 24, false), (20, 24, true), (50, 25, false), (10, 25, true), (9, 26, false), (51, 26, true),
    (49, 27, false), (11, 27, true), (7, 28, false), (53, 28, true), (45, 29, false), (15, 29, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 61 seed 1000000001 99671 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 1680 h v

end

end Pilot.Q61

namespace Pilot.S61
open Pilot.Q61

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,299015,?_,?_⟩, ⟨13,0,0,307206,?_,?_⟩, ⟨13,0,0,315397,?_,?_⟩, ⟨13,0,0,323588,?_,?_⟩,
    ⟨13,0,0,331779,?_,?_⟩, ⟨13,0,0,339970,?_,?_⟩, ⟨13,0,0,348161,?_,?_⟩, ⟨13,0,0,356352,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,364543,?_,?_⟩, ⟨13,0,0,372734,?_,?_⟩, ⟨13,0,0,380925,?_,?_⟩, ⟨13,0,0,389116,?_,?_⟩,
    ⟨13,0,0,397307,?_,?_⟩, ⟨13,0,0,405498,?_,?_⟩, ⟨13,0,0,413689,?_,?_⟩, ⟨13,0,0,421880,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,430071,?_,?_⟩, ⟨13,0,0,438262,?_,?_⟩, ⟨13,0,0,446453,?_,?_⟩, ⟨13,0,0,454644,?_,?_⟩,
    ⟨13,0,0,462835,?_,?_⟩, ⟨13,0,0,471026,?_,?_⟩, ⟨13,0,0,479217,?_,?_⟩, ⟨13,0,0,487408,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,495599,?_,?_⟩, ⟨13,0,0,503790,?_,?_⟩, ⟨13,0,0,511981,?_,?_⟩, ⟨13,0,0,520172,?_,?_⟩,
    ⟨13,0,0,528363,?_,?_⟩, ⟨13,0,0,536554,?_,?_⟩, ⟨13,0,0,544745,?_,?_⟩, ⟨13,0,0,552936,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,561127,?_,?_⟩, ⟨13,0,0,569318,?_,?_⟩, ⟨13,0,0,577509,?_,?_⟩, ⟨13,0,0,585700,?_,?_⟩,
    ⟨13,0,0,593891,?_,?_⟩, ⟨13,0,0,602082,?_,?_⟩, ⟨13,0,0,610273,?_,?_⟩, ⟨13,0,0,618464,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,626655,?_,?_⟩, ⟨13,0,0,634846,?_,?_⟩, ⟨13,0,0,643037,?_,?_⟩, ⟨13,0,0,651228,?_,?_⟩,
    ⟨13,0,0,659419,?_,?_⟩, ⟨13,0,0,667610,?_,?_⟩, ⟨13,0,0,675801,?_,?_⟩, ⟨13,0,0,683992,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,692183,?_,?_⟩, ⟨13,0,0,700374,?_,?_⟩, ⟨13,0,0,708565,?_,?_⟩, ⟨13,0,0,716756,?_,?_⟩,
    ⟨13,0,0,724947,?_,?_⟩, ⟨13,0,0,733138,?_,?_⟩, ⟨13,0,0,741329,?_,?_⟩, ⟨13,0,0,749520,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,757711,?_,?_⟩, ⟨13,0,0,765902,?_,?_⟩, ⟨13,0,0,774093,?_,?_⟩, ⟨13,0,0,782284,?_,?_⟩,
    ⟨13,0,0,790475,?_,?_⟩, ⟨13,0,0,798666,?_,?_⟩, ⟨13,0,0,806857,?_,?_⟩, ⟨13,0,0,815048,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,823239,?_,?_⟩, ⟨13,0,0,831430,?_,?_⟩, ⟨13,0,0,839621,?_,?_⟩, ⟨13,0,0,847812,?_,?_⟩,
    ⟨13,0,0,856003,?_,?_⟩, ⟨13,0,0,864194,?_,?_⟩, ⟨13,0,0,872385,?_,?_⟩, ⟨13,0,0,880576,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,888767,?_,?_⟩, ⟨13,0,0,896958,?_,?_⟩, ⟨13,0,0,905149,?_,?_⟩, ⟨13,0,0,913340,?_,?_⟩,
    ⟨13,0,0,921531,?_,?_⟩, ⟨13,0,0,929722,?_,?_⟩, ⟨13,0,0,937913,?_,?_⟩, ⟨13,0,0,946104,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,954295,?_,?_⟩, ⟨13,0,0,962486,?_,?_⟩, ⟨13,0,0,970677,?_,?_⟩, ⟨13,0,0,978868,?_,?_⟩,
    ⟨13,0,0,987059,?_,?_⟩, ⟨13,0,0,995250,?_,?_⟩, ⟨13,0,0,1003441,?_,?_⟩, ⟨13,0,0,1011632,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1019823,?_,?_⟩, ⟨13,0,0,1028014,?_,?_⟩, ⟨13,0,0,1036205,?_,?_⟩, ⟨13,0,0,1044396,?_,?_⟩,
    ⟨13,0,0,1052587,?_,?_⟩, ⟨13,0,0,1060778,?_,?_⟩, ⟨13,0,0,1068969,?_,?_⟩, ⟨13,0,0,1077160,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1085351,?_,?_⟩, ⟨13,0,0,1093542,?_,?_⟩, ⟨13,0,0,1101733,?_,?_⟩, ⟨13,0,0,1109924,?_,?_⟩,
    ⟨13,0,0,1118115,?_,?_⟩, ⟨13,0,0,1126306,?_,?_⟩, ⟨13,0,0,1134497,?_,?_⟩, ⟨13,0,0,1142688,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1150879,?_,?_⟩, ⟨13,0,0,1159070,?_,?_⟩, ⟨13,0,0,1167261,?_,?_⟩, ⟨13,0,0,1175452,?_,?_⟩,
    ⟨13,0,0,1183643,?_,?_⟩, ⟨13,0,0,1191834,?_,?_⟩, ⟨13,0,0,1200025,?_,?_⟩, ⟨13,0,0,1208216,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1216407,?_,?_⟩, ⟨13,0,0,1224598,?_,?_⟩, ⟨13,0,0,1232789,?_,?_⟩, ⟨13,0,0,1240980,?_,?_⟩,
    ⟨13,0,0,1249171,?_,?_⟩, ⟨13,0,0,1257362,?_,?_⟩, ⟨13,0,0,1265553,?_,?_⟩, ⟨13,1,0,1273744,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,1,1,1281935,?_,?_⟩, ⟨13,1,1,1290126,?_,?_⟩, ⟨13,1,1,1298317,?_,?_⟩, ⟨13,1,1,1306508,?_,?_⟩,
    ⟨13,1,1,1314699,?_,?_⟩, ⟨13,1,1,1322890,?_,?_⟩, ⟨13,2,1,1331081,?_,?_⟩, ⟨13,2,2,1339272,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b128 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,2,2,1347463,?_,?_⟩, ⟨13,2,2,1355654,?_,?_⟩, ⟨13,2,2,1363845,?_,?_⟩, ⟨13,2,3,1372036,?_,?_⟩,
    ⟨13,2,3,1380227,?_,?_⟩, ⟨13,3,3,1388418,?_,?_⟩, ⟨13,3,4,1396609,?_,?_⟩, ⟨13,3,4,1404800,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b136 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,3,5,1412991,?_,?_⟩, ⟨13,3,5,1421182,?_,?_⟩, ⟨13,3,6,1429373,?_,?_⟩, ⟨12,3,7,1437564,?_,?_⟩,
    ⟨12,4,7,1441659,?_,?_⟩, ⟨12,4,8,1445754,?_,?_⟩, ⟨12,4,8,1449849,?_,?_⟩, ⟨12,4,9,1453944,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b144 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,9,1458039,?_,?_⟩, ⟨12,4,10,1462134,?_,?_⟩, ⟨12,4,10,1466229,?_,?_⟩, ⟨12,4,11,1470324,?_,?_⟩,
    ⟨12,4,11,1474419,?_,?_⟩, ⟨12,4,12,1478514,?_,?_⟩, ⟨12,4,12,1482609,?_,?_⟩, ⟨12,4,13,1486704,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b152 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,14,1490799,?_,?_⟩, ⟨12,4,15,1494894,?_,?_⟩, ⟨12,5,15,1498989,?_,?_⟩, ⟨12,5,16,1503084,?_,?_⟩,
    ⟨12,5,17,1507179,?_,?_⟩, ⟨12,5,18,1511274,?_,?_⟩, ⟨12,5,19,1515369,?_,?_⟩, ⟨12,5,20,1519464,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b160 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,21,1523559,?_,?_⟩, ⟨12,5,22,1527654,?_,?_⟩, ⟨12,5,24,1531749,?_,?_⟩, ⟨12,5,25,1535844,?_,?_⟩,
    ⟨12,5,26,1539939,?_,?_⟩, ⟨12,5,28,1544034,?_,?_⟩, ⟨12,5,29,1548129,?_,?_⟩, ⟨12,6,31,1552224,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b168 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,32,1556319,?_,?_⟩, ⟨12,6,34,1560414,?_,?_⟩, ⟨12,6,36,1564509,?_,?_⟩, ⟨12,6,38,1568604,?_,?_⟩,
    ⟨12,6,40,1572699,?_,?_⟩, ⟨12,6,42,1576794,?_,?_⟩, ⟨12,6,44,1580889,?_,?_⟩, ⟨12,6,46,1584984,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b176 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,49,1589079,?_,?_⟩, ⟨12,6,52,1593174,?_,?_⟩, ⟨12,6,54,1597269,?_,?_⟩, ⟨12,6,57,1601364,?_,?_⟩,
    ⟨12,6,60,1605459,?_,?_⟩, ⟨12,7,64,1609554,?_,?_⟩, ⟨12,7,64,1613649,?_,?_⟩, ⟨12,7,64,1617744,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b184 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,64,1621839,?_,?_⟩, ⟨12,7,64,1625934,?_,?_⟩, ⟨12,7,64,1630029,?_,?_⟩, ⟨12,7,64,1634124,?_,?_⟩,
    ⟨12,7,64,1638219,?_,?_⟩, ⟨12,7,64,1642314,?_,?_⟩, ⟨10,7,64,1646409,?_,?_⟩, ⟨5,7,64,1647432,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b192 : List (Pilot.SegBox sg) := by
  refine [
    ⟨4,7,64,1647463,?_,?_⟩, ⟨4,7,64,1647478,?_,?_⟩, ⟨3,7,64,1647493,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s61 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120, b128, b136, b144, b152, b160, b168, b176, b184,
  b192].flatten

def l61 : List Nat := s61.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok61 : s61.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S61

import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 79, R = 20386. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q79

noncomputable section

def seed : Nat := 1461525534671986159680512246547154690230523229769

def us : List Nat := [
  0, 1, 4, 13, 40, 42, 48, 66, 41, 45, 57, 14, 43, 51, 75, 68,
  47, 63, 32, 18, 55, 8, 25, 76, 71, 56, 11, 34, 24, 73, 62, 29,
  9, 28, 6, 19, 58, 17, 52, 78, 77, 74, 65, 38, 36, 30, 12, 37,
  33, 21, 64, 35, 27, 3, 10, 31, 15, 46, 60, 23, 70, 53, 2, 7,
  22, 67, 44, 54, 5, 16, 49, 69, 50, 72, 59, 20, 61, 26]

def rs : List (Nat × Nat) := [
  (107, 13), (39, 12), (1, 10), (1, 7), (1, 5), (2, 4), (2, 3)]

def cfg : Pilot.SegP.Cfg := [
  (39, 29, 9, 1, 0, [
    (0, 0, false), (78, 0, false), (1, 1, false), (77, 1, false), (4, 2, false), (74, 2, false),
    (13, 3, false), (65, 3, false), (40, 4, false), (38, 4, false), (42, 5, false), (36, 5, false),
    (48, 6, false), (30, 6, false), (66, 7, false), (12, 7, false), (41, 8, false), (37, 8, false),
    (45, 9, false), (33, 9, false), (57, 10, false), (21, 10, false), (14, 11, false), (64, 11, false),
    (43, 12, false), (35, 12, false), (51, 13, false), (27, 13, false), (75, 14, false), (3, 14, false),
    (68, 15, false), (10, 15, false), (47, 16, false), (31, 16, false), (63, 17, false), (15, 17, false),
    (32, 18, false), (46, 18, false), (18, 19, false), (60, 19, false), (55, 20, false), (23, 20, false),
    (8, 21, false), (70, 21, false), (25, 22, false), (53, 22, false), (76, 23, false), (2, 23, false),
    (71, 24, false), (7, 24, false), (56, 25, false), (22, 25, false), (11, 26, false), (67, 26, false),
    (34, 27, false), (44, 27, false), (24, 28, false), (54, 28, false), (73, 29, false), (5, 29, false),
    (62, 30, false), (16, 30, false), (29, 31, false), (49, 31, false), (9, 32, false), (69, 32, false),
    (28, 33, false), (50, 33, false), (6, 34, false), (72, 34, false), (19, 35, false), (59, 35, false),
    (58, 36, false), (20, 36, false), (17, 37, false), (61, 37, false), (52, 38, false), (26, 38, false)]),
  (39, 27, 9, 0, 1, [
    (0, 0, false), (78, 0, true), (1, 1, false), (77, 1, true), (4, 2, false), (74, 2, true),
    (13, 3, false), (65, 3, true), (40, 4, false), (38, 4, true), (42, 5, false), (36, 5, true),
    (48, 6, false), (30, 6, true), (66, 7, false), (12, 7, true), (41, 8, false), (37, 8, true),
    (45, 9, false), (33, 9, true), (57, 10, false), (21, 10, true), (14, 11, false), (64, 11, true),
    (43, 12, false), (35, 12, true), (51, 13, false), (27, 13, true), (75, 14, false), (3, 14, true),
    (68, 15, false), (10, 15, true), (47, 16, false), (31, 16, true), (63, 17, false), (15, 17, true),
    (32, 18, false), (46, 18, true), (18, 19, false), (60, 19, true), (55, 20, false), (23, 20, true),
    (8, 21, false), (70, 21, true), (25, 22, false), (53, 22, true), (76, 23, false), (2, 23, true),
    (71, 24, false), (7, 24, true), (56, 25, false), (22, 25, true), (11, 26, false), (67, 26, true),
    (34, 27, false), (44, 27, true), (24, 28, false), (54, 28, true), (73, 29, false), (5, 29, true),
    (62, 30, false), (16, 30, true), (29, 31, false), (49, 31, true), (9, 32, false), (69, 32, true),
    (28, 33, false), (50, 33, true), (6, 34, false), (72, 34, true), (19, 35, false), (59, 35, true),
    (58, 36, false), (20, 36, true), (17, 37, false), (61, 37, true), (52, 38, false), (26, 38, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 79 seed 1000000001 76675 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 2184 h v

end

end Pilot.Q79

namespace Pilot.S79
open Pilot.Q79

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,230027,?_,?_⟩, ⟨13,0,0,238218,?_,?_⟩, ⟨13,0,0,246409,?_,?_⟩, ⟨13,0,0,254600,?_,?_⟩,
    ⟨13,0,0,262791,?_,?_⟩, ⟨13,0,0,270982,?_,?_⟩, ⟨13,0,0,279173,?_,?_⟩, ⟨13,0,0,287364,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,295555,?_,?_⟩, ⟨13,0,0,303746,?_,?_⟩, ⟨13,0,0,311937,?_,?_⟩, ⟨13,0,0,320128,?_,?_⟩,
    ⟨13,0,0,328319,?_,?_⟩, ⟨13,0,0,336510,?_,?_⟩, ⟨13,0,0,344701,?_,?_⟩, ⟨13,0,0,352892,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,361083,?_,?_⟩, ⟨13,0,0,369274,?_,?_⟩, ⟨13,0,0,377465,?_,?_⟩, ⟨13,0,0,385656,?_,?_⟩,
    ⟨13,0,0,393847,?_,?_⟩, ⟨13,0,0,402038,?_,?_⟩, ⟨13,0,0,410229,?_,?_⟩, ⟨13,0,0,418420,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,426611,?_,?_⟩, ⟨13,0,0,434802,?_,?_⟩, ⟨13,0,0,442993,?_,?_⟩, ⟨13,0,0,451184,?_,?_⟩,
    ⟨13,0,0,459375,?_,?_⟩, ⟨13,0,0,467566,?_,?_⟩, ⟨13,0,0,475757,?_,?_⟩, ⟨13,0,0,483948,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,492139,?_,?_⟩, ⟨13,0,0,500330,?_,?_⟩, ⟨13,0,0,508521,?_,?_⟩, ⟨13,0,0,516712,?_,?_⟩,
    ⟨13,0,0,524903,?_,?_⟩, ⟨13,0,0,533094,?_,?_⟩, ⟨13,0,0,541285,?_,?_⟩, ⟨13,0,0,549476,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,557667,?_,?_⟩, ⟨13,0,0,565858,?_,?_⟩, ⟨13,0,0,574049,?_,?_⟩, ⟨13,0,0,582240,?_,?_⟩,
    ⟨13,0,0,590431,?_,?_⟩, ⟨13,0,0,598622,?_,?_⟩, ⟨13,0,0,606813,?_,?_⟩, ⟨13,0,0,615004,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,623195,?_,?_⟩, ⟨13,0,0,631386,?_,?_⟩, ⟨13,0,0,639577,?_,?_⟩, ⟨13,0,0,647768,?_,?_⟩,
    ⟨13,0,0,655959,?_,?_⟩, ⟨13,0,0,664150,?_,?_⟩, ⟨13,0,0,672341,?_,?_⟩, ⟨13,0,0,680532,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,688723,?_,?_⟩, ⟨13,0,0,696914,?_,?_⟩, ⟨13,0,0,705105,?_,?_⟩, ⟨13,0,0,713296,?_,?_⟩,
    ⟨13,0,0,721487,?_,?_⟩, ⟨13,0,0,729678,?_,?_⟩, ⟨13,0,0,737869,?_,?_⟩, ⟨13,0,0,746060,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,754251,?_,?_⟩, ⟨13,0,0,762442,?_,?_⟩, ⟨13,0,0,770633,?_,?_⟩, ⟨13,0,0,778824,?_,?_⟩,
    ⟨13,0,0,787015,?_,?_⟩, ⟨13,0,0,795206,?_,?_⟩, ⟨13,0,0,803397,?_,?_⟩, ⟨13,0,0,811588,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,819779,?_,?_⟩, ⟨13,0,0,827970,?_,?_⟩, ⟨13,0,0,836161,?_,?_⟩, ⟨13,0,0,844352,?_,?_⟩,
    ⟨13,0,0,852543,?_,?_⟩, ⟨13,0,0,860734,?_,?_⟩, ⟨13,0,0,868925,?_,?_⟩, ⟨13,0,0,877116,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,885307,?_,?_⟩, ⟨13,0,0,893498,?_,?_⟩, ⟨13,0,0,901689,?_,?_⟩, ⟨13,0,0,909880,?_,?_⟩,
    ⟨13,0,0,918071,?_,?_⟩, ⟨13,0,0,926262,?_,?_⟩, ⟨13,0,0,934453,?_,?_⟩, ⟨13,0,0,942644,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,950835,?_,?_⟩, ⟨13,0,0,959026,?_,?_⟩, ⟨13,0,0,967217,?_,?_⟩, ⟨13,0,0,975408,?_,?_⟩,
    ⟨13,1,1,983599,?_,?_⟩, ⟨13,1,1,991790,?_,?_⟩, ⟨13,1,1,999981,?_,?_⟩, ⟨13,1,1,1008172,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,1,1,1016363,?_,?_⟩, ⟨13,2,1,1024554,?_,?_⟩, ⟨13,2,2,1032745,?_,?_⟩, ⟨13,2,2,1040936,?_,?_⟩,
    ⟨13,2,2,1049127,?_,?_⟩, ⟨13,2,3,1057318,?_,?_⟩, ⟨13,3,3,1065509,?_,?_⟩, ⟨13,3,4,1073700,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,3,4,1081891,?_,?_⟩, ⟨13,3,5,1090082,?_,?_⟩, ⟨13,3,6,1098273,?_,?_⟩, ⟨12,3,7,1106464,?_,?_⟩,
    ⟨12,4,7,1110559,?_,?_⟩, ⟨12,4,8,1114654,?_,?_⟩, ⟨12,4,9,1118749,?_,?_⟩, ⟨12,4,9,1122844,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,10,1126939,?_,?_⟩, ⟨12,4,11,1131034,?_,?_⟩, ⟨12,4,11,1135129,?_,?_⟩, ⟨12,4,12,1139224,?_,?_⟩,
    ⟨12,4,13,1143319,?_,?_⟩, ⟨12,4,14,1147414,?_,?_⟩, ⟨12,5,15,1151509,?_,?_⟩, ⟨12,5,16,1155604,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,17,1159699,?_,?_⟩, ⟨12,5,19,1163794,?_,?_⟩, ⟨12,5,20,1167889,?_,?_⟩, ⟨12,5,21,1171984,?_,?_⟩,
    ⟨12,5,23,1176079,?_,?_⟩, ⟨12,5,24,1180174,?_,?_⟩, ⟨12,5,26,1184269,?_,?_⟩, ⟨12,5,28,1188364,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b128 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,30,1192459,?_,?_⟩, ⟨12,6,32,1196554,?_,?_⟩, ⟨12,6,34,1200649,?_,?_⟩, ⟨12,6,37,1204744,?_,?_⟩,
    ⟨12,6,39,1208839,?_,?_⟩, ⟨12,6,42,1212934,?_,?_⟩, ⟨12,6,45,1217029,?_,?_⟩, ⟨12,6,48,1221124,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b136 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,51,1225219,?_,?_⟩, ⟨12,6,55,1229314,?_,?_⟩, ⟨12,6,59,1233409,?_,?_⟩, ⟨12,7,63,1237504,?_,?_⟩,
    ⟨12,7,64,1241599,?_,?_⟩, ⟨12,7,64,1245694,?_,?_⟩, ⟨12,7,64,1249789,?_,?_⟩, ⟨12,7,64,1253884,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b144 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,64,1257979,?_,?_⟩, ⟨12,7,64,1262074,?_,?_⟩, ⟨10,7,64,1266169,?_,?_⟩, ⟨7,7,64,1267192,?_,?_⟩,
    ⟨5,7,64,1267319,?_,?_⟩, ⟨4,7,64,1267350,?_,?_⟩, ⟨4,7,64,1267365,?_,?_⟩, ⟨3,7,64,1267380,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b152 : List (Pilot.SegBox sg) := by
  refine [
    ⟨3,7,50,1267387,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s79 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120, b128, b136, b144, b152].flatten

def l79 : List Nat := s79.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok79 : s79.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S79

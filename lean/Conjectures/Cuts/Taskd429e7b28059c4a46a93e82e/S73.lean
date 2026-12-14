import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 73, R = 22085. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q73

noncomputable section

def seed : Nat := 1461523696234634787857269771205342956289521788787

def us : List Nat := [
  0, 2, 12, 62, 20, 29, 1, 7, 37, 41, 61, 15, 4, 22, 39, 51,
  38, 46, 13, 67, 45, 8, 42, 66, 40, 56, 63, 25, 54, 53, 48, 23,
  44, 3, 17, 14, 72, 70, 60, 10, 52, 43, 71, 65, 35, 31, 11, 57,
  68, 50, 33, 21, 34, 26, 59, 5, 27, 64, 30, 6, 32, 16, 9, 47,
  18, 19, 24, 49, 28, 69, 55, 58]

def rs : List (Nat × Nat) := [
  (116, 13), (42, 12), (1, 10), (1, 9), (1, 7), (1, 4)]

def cfg : Pilot.SegP.Cfg := [
  (36, 29, 9, 1, 0, [
    (0, 0, false), (72, 0, false), (2, 1, false), (70, 1, false), (12, 2, false), (60, 2, false),
    (62, 3, false), (10, 3, false), (20, 4, false), (52, 4, false), (29, 5, false), (43, 5, false),
    (1, 6, false), (71, 6, false), (7, 7, false), (65, 7, false), (37, 8, false), (35, 8, false),
    (41, 9, false), (31, 9, false), (61, 10, false), (11, 10, false), (15, 11, false), (57, 11, false),
    (4, 12, false), (68, 12, false), (22, 13, false), (50, 13, false), (39, 14, false), (33, 14, false),
    (51, 15, false), (21, 15, false), (38, 16, false), (34, 16, false), (46, 17, false), (26, 17, false),
    (13, 18, false), (59, 18, false), (67, 19, false), (5, 19, false), (45, 20, false), (27, 20, false),
    (8, 21, false), (64, 21, false), (42, 22, false), (30, 22, false), (66, 23, false), (6, 23, false),
    (40, 24, false), (32, 24, false), (56, 25, false), (16, 25, false), (63, 26, false), (9, 26, false),
    (25, 27, false), (47, 27, false), (54, 28, false), (18, 28, false), (53, 29, false), (19, 29, false),
    (48, 30, false), (24, 30, false), (23, 31, false), (49, 31, false), (44, 32, false), (28, 32, false),
    (3, 33, false), (69, 33, false), (17, 34, false), (55, 34, false), (14, 35, false), (58, 35, false)]),
  (36, 27, 9, 0, 1, [
    (0, 0, false), (72, 0, true), (2, 1, false), (70, 1, true), (12, 2, false), (60, 2, true),
    (62, 3, false), (10, 3, true), (20, 4, false), (52, 4, true), (29, 5, false), (43, 5, true),
    (1, 6, false), (71, 6, true), (7, 7, false), (65, 7, true), (37, 8, false), (35, 8, true),
    (41, 9, false), (31, 9, true), (61, 10, false), (11, 10, true), (15, 11, false), (57, 11, true),
    (4, 12, false), (68, 12, true), (22, 13, false), (50, 13, true), (39, 14, false), (33, 14, true),
    (51, 15, false), (21, 15, true), (38, 16, false), (34, 16, true), (46, 17, false), (26, 17, true),
    (13, 18, false), (59, 18, true), (67, 19, false), (5, 19, true), (45, 20, false), (27, 20, true),
    (8, 21, false), (64, 21, true), (42, 22, false), (30, 22, true), (66, 23, false), (6, 23, true),
    (40, 24, false), (32, 24, true), (56, 25, false), (16, 25, true), (63, 26, false), (9, 26, true),
    (25, 27, false), (47, 27, true), (54, 28, false), (18, 28, true), (53, 29, false), (19, 29, true),
    (48, 30, false), (24, 30, true), (23, 31, false), (49, 31, true), (44, 32, false), (28, 32, true),
    (3, 33, false), (69, 33, true), (17, 34, false), (55, 34, true), (14, 35, false), (58, 35, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 73 seed 1000000001 83066 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 2016 h v

end

end Pilot.Q73

namespace Pilot.S73
open Pilot.Q73

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,249198,?_,?_⟩, ⟨13,0,0,257389,?_,?_⟩, ⟨13,0,0,265580,?_,?_⟩, ⟨13,0,0,273771,?_,?_⟩,
    ⟨13,0,0,281962,?_,?_⟩, ⟨13,0,0,290153,?_,?_⟩, ⟨13,0,0,298344,?_,?_⟩, ⟨13,0,0,306535,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,314726,?_,?_⟩, ⟨13,0,0,322917,?_,?_⟩, ⟨13,0,0,331108,?_,?_⟩, ⟨13,0,0,339299,?_,?_⟩,
    ⟨13,0,0,347490,?_,?_⟩, ⟨13,0,0,355681,?_,?_⟩, ⟨13,0,0,363872,?_,?_⟩, ⟨13,0,0,372063,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,380254,?_,?_⟩, ⟨13,0,0,388445,?_,?_⟩, ⟨13,0,0,396636,?_,?_⟩, ⟨13,0,0,404827,?_,?_⟩,
    ⟨13,0,0,413018,?_,?_⟩, ⟨13,0,0,421209,?_,?_⟩, ⟨13,0,0,429400,?_,?_⟩, ⟨13,0,0,437591,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,445782,?_,?_⟩, ⟨13,0,0,453973,?_,?_⟩, ⟨13,0,0,462164,?_,?_⟩, ⟨13,0,0,470355,?_,?_⟩,
    ⟨13,0,0,478546,?_,?_⟩, ⟨13,0,0,486737,?_,?_⟩, ⟨13,0,0,494928,?_,?_⟩, ⟨13,0,0,503119,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,511310,?_,?_⟩, ⟨13,0,0,519501,?_,?_⟩, ⟨13,0,0,527692,?_,?_⟩, ⟨13,0,0,535883,?_,?_⟩,
    ⟨13,0,0,544074,?_,?_⟩, ⟨13,0,0,552265,?_,?_⟩, ⟨13,0,0,560456,?_,?_⟩, ⟨13,0,0,568647,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,576838,?_,?_⟩, ⟨13,0,0,585029,?_,?_⟩, ⟨13,0,0,593220,?_,?_⟩, ⟨13,0,0,601411,?_,?_⟩,
    ⟨13,0,0,609602,?_,?_⟩, ⟨13,0,0,617793,?_,?_⟩, ⟨13,0,0,625984,?_,?_⟩, ⟨13,0,0,634175,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,642366,?_,?_⟩, ⟨13,0,0,650557,?_,?_⟩, ⟨13,0,0,658748,?_,?_⟩, ⟨13,0,0,666939,?_,?_⟩,
    ⟨13,0,0,675130,?_,?_⟩, ⟨13,0,0,683321,?_,?_⟩, ⟨13,0,0,691512,?_,?_⟩, ⟨13,0,0,699703,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,707894,?_,?_⟩, ⟨13,0,0,716085,?_,?_⟩, ⟨13,0,0,724276,?_,?_⟩, ⟨13,0,0,732467,?_,?_⟩,
    ⟨13,0,0,740658,?_,?_⟩, ⟨13,0,0,748849,?_,?_⟩, ⟨13,0,0,757040,?_,?_⟩, ⟨13,0,0,765231,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,773422,?_,?_⟩, ⟨13,0,0,781613,?_,?_⟩, ⟨13,0,0,789804,?_,?_⟩, ⟨13,0,0,797995,?_,?_⟩,
    ⟨13,0,0,806186,?_,?_⟩, ⟨13,0,0,814377,?_,?_⟩, ⟨13,0,0,822568,?_,?_⟩, ⟨13,0,0,830759,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,838950,?_,?_⟩, ⟨13,0,0,847141,?_,?_⟩, ⟨13,0,0,855332,?_,?_⟩, ⟨13,0,0,863523,?_,?_⟩,
    ⟨13,0,0,871714,?_,?_⟩, ⟨13,0,0,879905,?_,?_⟩, ⟨13,0,0,888096,?_,?_⟩, ⟨13,0,0,896287,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,904478,?_,?_⟩, ⟨13,0,0,912669,?_,?_⟩, ⟨13,0,0,920860,?_,?_⟩, ⟨13,0,0,929051,?_,?_⟩,
    ⟨13,0,0,937242,?_,?_⟩, ⟨13,0,0,945433,?_,?_⟩, ⟨13,0,0,953624,?_,?_⟩, ⟨13,0,0,961815,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,970006,?_,?_⟩, ⟨13,0,0,978197,?_,?_⟩, ⟨13,0,0,986388,?_,?_⟩, ⟨13,0,0,994579,?_,?_⟩,
    ⟨13,0,0,1002770,?_,?_⟩, ⟨13,0,0,1010961,?_,?_⟩, ⟨13,0,0,1019152,?_,?_⟩, ⟨13,0,0,1027343,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1035534,?_,?_⟩, ⟨13,0,0,1043725,?_,?_⟩, ⟨13,0,0,1051916,?_,?_⟩, ⟨13,1,0,1060107,?_,?_⟩,
    ⟨13,1,1,1068298,?_,?_⟩, ⟨13,1,1,1076489,?_,?_⟩, ⟨13,1,1,1084680,?_,?_⟩, ⟨13,1,1,1092871,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,1,1,1101062,?_,?_⟩, ⟨13,2,1,1109253,?_,?_⟩, ⟨13,2,2,1117444,?_,?_⟩, ⟨13,2,2,1125635,?_,?_⟩,
    ⟨13,2,2,1133826,?_,?_⟩, ⟨13,2,3,1142017,?_,?_⟩, ⟨13,3,3,1150208,?_,?_⟩, ⟨13,3,4,1158399,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,3,4,1166590,?_,?_⟩, ⟨13,3,5,1174781,?_,?_⟩, ⟨13,3,5,1182972,?_,?_⟩, ⟨13,3,6,1191163,?_,?_⟩,
    ⟨12,3,7,1199354,?_,?_⟩, ⟨12,4,8,1203449,?_,?_⟩, ⟨12,4,8,1207544,?_,?_⟩, ⟨12,4,9,1211639,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,9,1215734,?_,?_⟩, ⟨12,4,10,1219829,?_,?_⟩, ⟨12,4,10,1223924,?_,?_⟩, ⟨12,4,11,1228019,?_,?_⟩,
    ⟨12,4,12,1232114,?_,?_⟩, ⟨12,4,13,1236209,?_,?_⟩, ⟨12,4,13,1240304,?_,?_⟩, ⟨12,4,14,1244399,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b128 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,15,1248494,?_,?_⟩, ⟨12,5,16,1252589,?_,?_⟩, ⟨12,5,17,1256684,?_,?_⟩, ⟨12,5,19,1260779,?_,?_⟩,
    ⟨12,5,20,1264874,?_,?_⟩, ⟨12,5,21,1268969,?_,?_⟩, ⟨12,5,22,1273064,?_,?_⟩, ⟨12,5,24,1277159,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b136 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,25,1281254,?_,?_⟩, ⟨12,5,27,1285349,?_,?_⟩, ⟨12,5,29,1289444,?_,?_⟩, ⟨12,6,31,1293539,?_,?_⟩,
    ⟨12,6,33,1297634,?_,?_⟩, ⟨12,6,35,1301729,?_,?_⟩, ⟨12,6,37,1305824,?_,?_⟩, ⟨12,6,39,1309919,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b144 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,42,1314014,?_,?_⟩, ⟨12,6,45,1318109,?_,?_⟩, ⟨12,6,48,1322204,?_,?_⟩, ⟨12,6,51,1326299,?_,?_⟩,
    ⟨12,6,54,1330394,?_,?_⟩, ⟨12,6,57,1334489,?_,?_⟩, ⟨12,7,61,1338584,?_,?_⟩, ⟨12,7,64,1342679,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b152 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,64,1346774,?_,?_⟩, ⟨12,7,64,1350869,?_,?_⟩, ⟨12,7,64,1354964,?_,?_⟩, ⟨12,7,64,1359059,?_,?_⟩,
    ⟨12,7,64,1363154,?_,?_⟩, ⟨12,7,64,1367249,?_,?_⟩, ⟨10,7,64,1371344,?_,?_⟩, ⟨9,7,64,1372367,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b160 : List (Pilot.SegBox sg) := by
  refine [
    ⟨7,7,64,1372878,?_,?_⟩, ⟨4,7,64,1373005,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s73 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120, b128, b136, b144, b152, b160].flatten

def l73 : List Nat := s73.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok73 : s73.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S73

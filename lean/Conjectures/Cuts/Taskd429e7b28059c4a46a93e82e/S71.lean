import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 71, R = 22715. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q71

noncomputable section

def seed : Nat := 1461523084426960629033437323925339247642512373337

def us : List Nat := [
  0, 3, 24, 29, 64, 25, 36, 42, 13, 23, 22, 15, 37, 49, 62, 11,
  9, 66, 39, 63, 18, 58, 54, 26, 43, 20, 1, 10, 2, 17, 51, 5,
  38, 56, 40, 70, 67, 46, 41, 6, 45, 34, 28, 57, 47, 48, 55, 33,
  21, 8, 59, 61, 4, 31, 7, 52, 12, 16, 44, 27, 50, 69, 60, 68,
  53, 19, 65, 32, 14, 30]

def rs : List (Nat × Nat) := [
  (119, 13), (44, 12), (1, 9), (1, 8), (1, 7), (2, 4), (7, 3)]

def cfg : Pilot.SegP.Cfg := [
  (35, 29, 9, 1, 0, [
    (0, 0, false), (70, 0, false), (3, 1, false), (67, 1, false), (24, 2, false), (46, 2, false),
    (29, 3, false), (41, 3, false), (64, 4, false), (6, 4, false), (25, 5, false), (45, 5, false),
    (36, 6, false), (34, 6, false), (42, 7, false), (28, 7, false), (13, 8, false), (57, 8, false),
    (23, 9, false), (47, 9, false), (22, 10, false), (48, 10, false), (15, 11, false), (55, 11, false),
    (37, 12, false), (33, 12, false), (49, 13, false), (21, 13, false), (62, 14, false), (8, 14, false),
    (11, 15, false), (59, 15, false), (9, 16, false), (61, 16, false), (66, 17, false), (4, 17, false),
    (39, 18, false), (31, 18, false), (63, 19, false), (7, 19, false), (18, 20, false), (52, 20, false),
    (58, 21, false), (12, 21, false), (54, 22, false), (16, 22, false), (26, 23, false), (44, 23, false),
    (43, 24, false), (27, 24, false), (20, 25, false), (50, 25, false), (1, 26, false), (69, 26, false),
    (10, 27, false), (60, 27, false), (2, 28, false), (68, 28, false), (17, 29, false), (53, 29, false),
    (51, 30, false), (19, 30, false), (5, 31, false), (65, 31, false), (38, 32, false), (32, 32, false),
    (56, 33, false), (14, 33, false), (40, 34, false), (30, 34, false)]),
  (35, 27, 9, 0, 1, [
    (0, 0, false), (70, 0, true), (3, 1, false), (67, 1, true), (24, 2, false), (46, 2, true),
    (29, 3, false), (41, 3, true), (64, 4, false), (6, 4, true), (25, 5, false), (45, 5, true),
    (36, 6, false), (34, 6, true), (42, 7, false), (28, 7, true), (13, 8, false), (57, 8, true),
    (23, 9, false), (47, 9, true), (22, 10, false), (48, 10, true), (15, 11, false), (55, 11, true),
    (37, 12, false), (33, 12, true), (49, 13, false), (21, 13, true), (62, 14, false), (8, 14, true),
    (11, 15, false), (59, 15, true), (9, 16, false), (61, 16, true), (66, 17, false), (4, 17, true),
    (39, 18, false), (31, 18, true), (63, 19, false), (7, 19, true), (18, 20, false), (52, 20, true),
    (58, 21, false), (12, 21, true), (54, 22, false), (16, 22, true), (26, 23, false), (44, 23, true),
    (43, 24, false), (27, 24, true), (20, 25, false), (50, 25, true), (1, 26, false), (69, 26, true),
    (10, 27, false), (60, 27, true), (2, 28, false), (68, 28, true), (17, 29, false), (53, 29, true),
    (51, 30, false), (19, 30, true), (5, 31, false), (65, 31, true), (38, 32, false), (32, 32, true),
    (56, 33, false), (14, 33, true), (40, 34, false), (30, 34, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 71 seed 1000000001 85435 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 1960 h v

end

end Pilot.Q71

namespace Pilot.S71
open Pilot.Q71

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,256306,?_,?_⟩, ⟨13,0,0,264497,?_,?_⟩, ⟨13,0,0,272688,?_,?_⟩, ⟨13,0,0,280879,?_,?_⟩,
    ⟨13,0,0,289070,?_,?_⟩, ⟨13,0,0,297261,?_,?_⟩, ⟨13,0,0,305452,?_,?_⟩, ⟨13,0,0,313643,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,321834,?_,?_⟩, ⟨13,0,0,330025,?_,?_⟩, ⟨13,0,0,338216,?_,?_⟩, ⟨13,0,0,346407,?_,?_⟩,
    ⟨13,0,0,354598,?_,?_⟩, ⟨13,0,0,362789,?_,?_⟩, ⟨13,0,0,370980,?_,?_⟩, ⟨13,0,0,379171,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,387362,?_,?_⟩, ⟨13,0,0,395553,?_,?_⟩, ⟨13,0,0,403744,?_,?_⟩, ⟨13,0,0,411935,?_,?_⟩,
    ⟨13,0,0,420126,?_,?_⟩, ⟨13,0,0,428317,?_,?_⟩, ⟨13,0,0,436508,?_,?_⟩, ⟨13,0,0,444699,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,452890,?_,?_⟩, ⟨13,0,0,461081,?_,?_⟩, ⟨13,0,0,469272,?_,?_⟩, ⟨13,0,0,477463,?_,?_⟩,
    ⟨13,0,0,485654,?_,?_⟩, ⟨13,0,0,493845,?_,?_⟩, ⟨13,0,0,502036,?_,?_⟩, ⟨13,0,0,510227,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,518418,?_,?_⟩, ⟨13,0,0,526609,?_,?_⟩, ⟨13,0,0,534800,?_,?_⟩, ⟨13,0,0,542991,?_,?_⟩,
    ⟨13,0,0,551182,?_,?_⟩, ⟨13,0,0,559373,?_,?_⟩, ⟨13,0,0,567564,?_,?_⟩, ⟨13,0,0,575755,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,583946,?_,?_⟩, ⟨13,0,0,592137,?_,?_⟩, ⟨13,0,0,600328,?_,?_⟩, ⟨13,0,0,608519,?_,?_⟩,
    ⟨13,0,0,616710,?_,?_⟩, ⟨13,0,0,624901,?_,?_⟩, ⟨13,0,0,633092,?_,?_⟩, ⟨13,0,0,641283,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,649474,?_,?_⟩, ⟨13,0,0,657665,?_,?_⟩, ⟨13,0,0,665856,?_,?_⟩, ⟨13,0,0,674047,?_,?_⟩,
    ⟨13,0,0,682238,?_,?_⟩, ⟨13,0,0,690429,?_,?_⟩, ⟨13,0,0,698620,?_,?_⟩, ⟨13,0,0,706811,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,715002,?_,?_⟩, ⟨13,0,0,723193,?_,?_⟩, ⟨13,0,0,731384,?_,?_⟩, ⟨13,0,0,739575,?_,?_⟩,
    ⟨13,0,0,747766,?_,?_⟩, ⟨13,0,0,755957,?_,?_⟩, ⟨13,0,0,764148,?_,?_⟩, ⟨13,0,0,772339,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,780530,?_,?_⟩, ⟨13,0,0,788721,?_,?_⟩, ⟨13,0,0,796912,?_,?_⟩, ⟨13,0,0,805103,?_,?_⟩,
    ⟨13,0,0,813294,?_,?_⟩, ⟨13,0,0,821485,?_,?_⟩, ⟨13,0,0,829676,?_,?_⟩, ⟨13,0,0,837867,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,846058,?_,?_⟩, ⟨13,0,0,854249,?_,?_⟩, ⟨13,0,0,862440,?_,?_⟩, ⟨13,0,0,870631,?_,?_⟩,
    ⟨13,0,0,878822,?_,?_⟩, ⟨13,0,0,887013,?_,?_⟩, ⟨13,0,0,895204,?_,?_⟩, ⟨13,0,0,903395,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,911586,?_,?_⟩, ⟨13,0,0,919777,?_,?_⟩, ⟨13,0,0,927968,?_,?_⟩, ⟨13,0,0,936159,?_,?_⟩,
    ⟨13,0,0,944350,?_,?_⟩, ⟨13,0,0,952541,?_,?_⟩, ⟨13,0,0,960732,?_,?_⟩, ⟨13,0,0,968923,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,977114,?_,?_⟩, ⟨13,0,0,985305,?_,?_⟩, ⟨13,0,0,993496,?_,?_⟩, ⟨13,0,0,1001687,?_,?_⟩,
    ⟨13,0,0,1009878,?_,?_⟩, ⟨13,0,0,1018069,?_,?_⟩, ⟨13,0,0,1026260,?_,?_⟩, ⟨13,0,0,1034451,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1042642,?_,?_⟩, ⟨13,0,0,1050833,?_,?_⟩, ⟨13,0,0,1059024,?_,?_⟩, ⟨13,0,0,1067215,?_,?_⟩,
    ⟨13,0,0,1075406,?_,?_⟩, ⟨13,0,0,1083597,?_,?_⟩, ⟨13,1,0,1091788,?_,?_⟩, ⟨13,1,1,1099979,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,1,1,1108170,?_,?_⟩, ⟨13,1,1,1116361,?_,?_⟩, ⟨13,1,1,1124552,?_,?_⟩, ⟨13,1,1,1132743,?_,?_⟩,
    ⟨13,2,1,1140934,?_,?_⟩, ⟨13,2,2,1149125,?_,?_⟩, ⟨13,2,2,1157316,?_,?_⟩, ⟨13,2,2,1165507,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,2,3,1173698,?_,?_⟩, ⟨13,2,3,1181889,?_,?_⟩, ⟨13,3,3,1190080,?_,?_⟩, ⟨13,3,4,1198271,?_,?_⟩,
    ⟨13,3,5,1206462,?_,?_⟩, ⟨13,3,5,1214653,?_,?_⟩, ⟨13,3,6,1222844,?_,?_⟩, ⟨12,3,7,1231035,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,7,1235130,?_,?_⟩, ⟨12,4,8,1239225,?_,?_⟩, ⟨12,4,8,1243320,?_,?_⟩, ⟨12,4,9,1247415,?_,?_⟩,
    ⟨12,4,9,1251510,?_,?_⟩, ⟨12,4,10,1255605,?_,?_⟩, ⟨12,4,11,1259700,?_,?_⟩, ⟨12,4,11,1263795,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b128 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,12,1267890,?_,?_⟩, ⟨12,4,13,1271985,?_,?_⟩, ⟨12,4,14,1276080,?_,?_⟩, ⟨12,4,14,1280175,?_,?_⟩,
    ⟨12,5,15,1284270,?_,?_⟩, ⟨12,5,16,1288365,?_,?_⟩, ⟨12,5,17,1292460,?_,?_⟩, ⟨12,5,18,1296555,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b136 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,20,1300650,?_,?_⟩, ⟨12,5,21,1304745,?_,?_⟩, ⟨12,5,22,1308840,?_,?_⟩, ⟨12,5,24,1312935,?_,?_⟩,
    ⟨12,5,25,1317030,?_,?_⟩, ⟨12,5,27,1321125,?_,?_⟩, ⟨12,5,28,1325220,?_,?_⟩, ⟨12,6,30,1329315,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b144 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,32,1333410,?_,?_⟩, ⟨12,6,34,1337505,?_,?_⟩, ⟨12,6,36,1341600,?_,?_⟩, ⟨12,6,38,1345695,?_,?_⟩,
    ⟨12,6,41,1349790,?_,?_⟩, ⟨12,6,43,1353885,?_,?_⟩, ⟨12,6,46,1357980,?_,?_⟩, ⟨12,6,49,1362075,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b152 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,52,1366170,?_,?_⟩, ⟨12,6,55,1370265,?_,?_⟩, ⟨12,6,59,1374360,?_,?_⟩, ⟨12,7,63,1378455,?_,?_⟩,
    ⟨12,7,64,1382550,?_,?_⟩, ⟨12,7,64,1386645,?_,?_⟩, ⟨12,7,64,1390740,?_,?_⟩, ⟨12,7,64,1394835,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b160 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,64,1398930,?_,?_⟩, ⟨12,7,64,1403025,?_,?_⟩, ⟨12,7,64,1407120,?_,?_⟩, ⟨9,7,64,1411215,?_,?_⟩,
    ⟨8,7,64,1411726,?_,?_⟩, ⟨7,7,64,1411981,?_,?_⟩, ⟨4,7,64,1412108,?_,?_⟩, ⟨4,7,64,1412123,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b168 : List (Pilot.SegBox sg) := by
  refine [
    ⟨3,7,64,1412138,?_,?_⟩, ⟨3,7,64,1412145,?_,?_⟩, ⟨3,7,64,1412152,?_,?_⟩, ⟨3,7,64,1412159,?_,?_⟩,
    ⟨3,7,64,1412166,?_,?_⟩, ⟨3,7,64,1412173,?_,?_⟩, ⟨3,7,64,1412180,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s71 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120, b128, b136, b144, b152, b160, b168].flatten

def l71 : List Nat := s71.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok71 : s71.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S71

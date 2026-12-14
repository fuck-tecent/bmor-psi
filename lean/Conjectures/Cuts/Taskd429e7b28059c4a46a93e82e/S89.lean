import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 89, R = 18071. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q89

noncomputable section

def seed : Nat := 1461528596088335050338405348383358172141967983804

def us : List Nat := [
  0, 1, 4, 13, 40, 32, 8, 25, 76, 51, 65, 18, 55, 77, 54, 74,
  45, 47, 53, 71, 36, 20, 61, 6, 19, 58, 86, 81, 66, 21, 64, 15,
  46, 50, 62, 9, 28, 85, 78, 57, 83, 72, 39, 29, 88, 87, 84, 75,
  48, 56, 80, 63, 12, 37, 23, 70, 33, 11, 34, 14, 43, 41, 35, 17,
  52, 68, 27, 82, 69, 30, 2, 7, 22, 67, 24, 73, 42, 38, 26, 79,
  60, 3, 10, 31, 5, 16, 49, 59]

def rs : List (Nat × Nat) := [
  (95, 13), (34, 12), (1, 11), (1, 6), (1, 5), (1, 4), (5, 3)]

def cfg : Pilot.SegP.Cfg := [
  (44, 30, 9, 1, 0, [
    (0, 0, false), (88, 0, false), (1, 1, false), (87, 1, false), (4, 2, false), (84, 2, false),
    (13, 3, false), (75, 3, false), (40, 4, false), (48, 4, false), (32, 5, false), (56, 5, false),
    (8, 6, false), (80, 6, false), (25, 7, false), (63, 7, false), (76, 8, false), (12, 8, false),
    (51, 9, false), (37, 9, false), (65, 10, false), (23, 10, false), (18, 11, false), (70, 11, false),
    (55, 12, false), (33, 12, false), (77, 13, false), (11, 13, false), (54, 14, false), (34, 14, false),
    (74, 15, false), (14, 15, false), (45, 16, false), (43, 16, false), (47, 17, false), (41, 17, false),
    (53, 18, false), (35, 18, false), (71, 19, false), (17, 19, false), (36, 20, false), (52, 20, false),
    (20, 21, false), (68, 21, false), (61, 22, false), (27, 22, false), (6, 23, false), (82, 23, false),
    (19, 24, false), (69, 24, false), (58, 25, false), (30, 25, false), (86, 26, false), (2, 26, false),
    (81, 27, false), (7, 27, false), (66, 28, false), (22, 28, false), (21, 29, false), (67, 29, false),
    (64, 30, false), (24, 30, false), (15, 31, false), (73, 31, false), (46, 32, false), (42, 32, false),
    (50, 33, false), (38, 33, false), (62, 34, false), (26, 34, false), (9, 35, false), (79, 35, false),
    (28, 36, false), (60, 36, false), (85, 37, false), (3, 37, false), (78, 38, false), (10, 38, false),
    (57, 39, false), (31, 39, false), (83, 40, false), (5, 40, false), (72, 41, false), (16, 41, false),
    (39, 42, false), (49, 42, false), (29, 43, false), (59, 43, false)]),
  (44, 27, 9, 0, 1, [
    (0, 0, false), (88, 0, true), (1, 1, false), (87, 1, true), (4, 2, false), (84, 2, true),
    (13, 3, false), (75, 3, true), (40, 4, false), (48, 4, true), (32, 5, false), (56, 5, true),
    (8, 6, false), (80, 6, true), (25, 7, false), (63, 7, true), (76, 8, false), (12, 8, true),
    (51, 9, false), (37, 9, true), (65, 10, false), (23, 10, true), (18, 11, false), (70, 11, true),
    (55, 12, false), (33, 12, true), (77, 13, false), (11, 13, true), (54, 14, false), (34, 14, true),
    (74, 15, false), (14, 15, true), (45, 16, false), (43, 16, true), (47, 17, false), (41, 17, true),
    (53, 18, false), (35, 18, true), (71, 19, false), (17, 19, true), (36, 20, false), (52, 20, true),
    (20, 21, false), (68, 21, true), (61, 22, false), (27, 22, true), (6, 23, false), (82, 23, true),
    (19, 24, false), (69, 24, true), (58, 25, false), (30, 25, true), (86, 26, false), (2, 26, true),
    (81, 27, false), (7, 27, true), (66, 28, false), (22, 28, true), (21, 29, false), (67, 29, true),
    (64, 30, false), (24, 30, true), (15, 31, false), (73, 31, true), (46, 32, false), (42, 32, true),
    (50, 33, false), (38, 33, true), (62, 34, false), (26, 34, true), (9, 35, false), (79, 35, true),
    (28, 36, false), (60, 36, true), (85, 37, false), (3, 37, true), (78, 38, false), (10, 38, true),
    (57, 39, false), (31, 39, true), (83, 40, false), (5, 40, true), (72, 41, false), (16, 41, true),
    (39, 42, false), (49, 42, true), (29, 43, false), (59, 43, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 89 seed 1000000001 67968 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 2508 h v

end

end Pilot.Q89

namespace Pilot.S89
open Pilot.Q89

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,203905,?_,?_⟩, ⟨13,0,0,212096,?_,?_⟩, ⟨13,0,0,220287,?_,?_⟩, ⟨13,0,0,228478,?_,?_⟩,
    ⟨13,0,0,236669,?_,?_⟩, ⟨13,0,0,244860,?_,?_⟩, ⟨13,0,0,253051,?_,?_⟩, ⟨13,0,0,261242,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,269433,?_,?_⟩, ⟨13,0,0,277624,?_,?_⟩, ⟨13,0,0,285815,?_,?_⟩, ⟨13,0,0,294006,?_,?_⟩,
    ⟨13,0,0,302197,?_,?_⟩, ⟨13,0,0,310388,?_,?_⟩, ⟨13,0,0,318579,?_,?_⟩, ⟨13,0,0,326770,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,334961,?_,?_⟩, ⟨13,0,0,343152,?_,?_⟩, ⟨13,0,0,351343,?_,?_⟩, ⟨13,0,0,359534,?_,?_⟩,
    ⟨13,0,0,367725,?_,?_⟩, ⟨13,0,0,375916,?_,?_⟩, ⟨13,0,0,384107,?_,?_⟩, ⟨13,0,0,392298,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,400489,?_,?_⟩, ⟨13,0,0,408680,?_,?_⟩, ⟨13,0,0,416871,?_,?_⟩, ⟨13,0,0,425062,?_,?_⟩,
    ⟨13,0,0,433253,?_,?_⟩, ⟨13,0,0,441444,?_,?_⟩, ⟨13,0,0,449635,?_,?_⟩, ⟨13,0,0,457826,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,466017,?_,?_⟩, ⟨13,0,0,474208,?_,?_⟩, ⟨13,0,0,482399,?_,?_⟩, ⟨13,0,0,490590,?_,?_⟩,
    ⟨13,0,0,498781,?_,?_⟩, ⟨13,0,0,506972,?_,?_⟩, ⟨13,0,0,515163,?_,?_⟩, ⟨13,0,0,523354,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,531545,?_,?_⟩, ⟨13,0,0,539736,?_,?_⟩, ⟨13,0,0,547927,?_,?_⟩, ⟨13,0,0,556118,?_,?_⟩,
    ⟨13,0,0,564309,?_,?_⟩, ⟨13,0,0,572500,?_,?_⟩, ⟨13,0,0,580691,?_,?_⟩, ⟨13,0,0,588882,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,597073,?_,?_⟩, ⟨13,0,0,605264,?_,?_⟩, ⟨13,0,0,613455,?_,?_⟩, ⟨13,0,0,621646,?_,?_⟩,
    ⟨13,0,0,629837,?_,?_⟩, ⟨13,0,0,638028,?_,?_⟩, ⟨13,0,0,646219,?_,?_⟩, ⟨13,0,0,654410,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,662601,?_,?_⟩, ⟨13,0,0,670792,?_,?_⟩, ⟨13,0,0,678983,?_,?_⟩, ⟨13,0,0,687174,?_,?_⟩,
    ⟨13,0,0,695365,?_,?_⟩, ⟨13,0,0,703556,?_,?_⟩, ⟨13,0,0,711747,?_,?_⟩, ⟨13,0,0,719938,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,728129,?_,?_⟩, ⟨13,0,0,736320,?_,?_⟩, ⟨13,0,0,744511,?_,?_⟩, ⟨13,0,0,752702,?_,?_⟩,
    ⟨13,0,0,760893,?_,?_⟩, ⟨13,0,0,769084,?_,?_⟩, ⟨13,0,0,777275,?_,?_⟩, ⟨13,0,0,785466,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,793657,?_,?_⟩, ⟨13,0,0,801848,?_,?_⟩, ⟨13,0,0,810039,?_,?_⟩, ⟨13,0,0,818230,?_,?_⟩,
    ⟨13,0,0,826421,?_,?_⟩, ⟨13,0,0,834612,?_,?_⟩, ⟨13,0,0,842803,?_,?_⟩, ⟨13,0,0,850994,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,859185,?_,?_⟩, ⟨13,1,0,867376,?_,?_⟩, ⟨13,1,1,875567,?_,?_⟩, ⟨13,1,1,883758,?_,?_⟩,
    ⟨13,1,1,891949,?_,?_⟩, ⟨13,1,1,900140,?_,?_⟩, ⟨13,2,1,908331,?_,?_⟩, ⟨13,2,2,916522,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,2,2,924713,?_,?_⟩, ⟨13,2,3,932904,?_,?_⟩, ⟨13,3,3,941095,?_,?_⟩, ⟨13,3,4,949286,?_,?_⟩,
    ⟨13,3,4,957477,?_,?_⟩, ⟨13,3,5,965668,?_,?_⟩, ⟨13,3,6,973859,?_,?_⟩, ⟨12,4,7,982050,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,8,986145,?_,?_⟩, ⟨12,4,8,990240,?_,?_⟩, ⟨12,4,9,994335,?_,?_⟩, ⟨12,4,10,998430,?_,?_⟩,
    ⟨12,4,11,1002525,?_,?_⟩, ⟨12,4,12,1006620,?_,?_⟩, ⟨12,4,12,1010715,?_,?_⟩, ⟨12,4,13,1014810,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,15,1018905,?_,?_⟩, ⟨12,5,16,1023000,?_,?_⟩, ⟨12,5,17,1027095,?_,?_⟩, ⟨12,5,18,1031190,?_,?_⟩,
    ⟨12,5,20,1035285,?_,?_⟩, ⟨12,5,21,1039380,?_,?_⟩, ⟨12,5,23,1043475,?_,?_⟩, ⟨12,5,25,1047570,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,27,1051665,?_,?_⟩, ⟨12,6,29,1055760,?_,?_⟩, ⟨12,6,32,1059855,?_,?_⟩, ⟨12,6,34,1063950,?_,?_⟩,
    ⟨12,6,37,1068045,?_,?_⟩, ⟨12,6,40,1072140,?_,?_⟩, ⟨12,6,43,1076235,?_,?_⟩, ⟨12,6,46,1080330,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,50,1084425,?_,?_⟩, ⟨12,6,54,1088520,?_,?_⟩, ⟨12,6,58,1092615,?_,?_⟩, ⟨12,7,63,1096710,?_,?_⟩,
    ⟨12,7,64,1100805,?_,?_⟩, ⟨12,7,64,1104900,?_,?_⟩, ⟨12,7,64,1108995,?_,?_⟩, ⟨12,7,64,1113090,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b128 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,64,1117185,?_,?_⟩, ⟨11,7,64,1121280,?_,?_⟩, ⟨6,7,64,1123327,?_,?_⟩, ⟨5,7,64,1123390,?_,?_⟩,
    ⟨4,7,64,1123421,?_,?_⟩, ⟨3,7,64,1123436,?_,?_⟩, ⟨3,7,64,1123443,?_,?_⟩, ⟨3,7,64,1123450,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b136 : List (Pilot.SegBox sg) := by
  refine [
    ⟨3,7,64,1123457,?_,?_⟩, ⟨3,7,43,1123464,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s89 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120, b128, b136].flatten

def l89 : List Nat := s89.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok89 : s89.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S89

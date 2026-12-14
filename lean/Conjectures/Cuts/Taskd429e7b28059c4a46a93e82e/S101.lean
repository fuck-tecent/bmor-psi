import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 101, R = 15900. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q101

noncomputable section

def seed : Nat := 1461532277099396872528613884031586522730878372130

def us : List Nat := [
  0, 51, 52, 54, 58, 66, 82, 13, 77, 3, 57, 64, 78, 5, 61, 72,
  94, 37, 24, 99, 47, 44, 38, 26, 2, 55, 60, 70, 90, 29, 8, 67,
  84, 17, 85, 19, 89, 27, 4, 59, 68, 86, 21, 93, 35, 20, 91, 31,
  12, 75, 100, 49, 48, 46, 42, 34, 18, 87, 23, 97, 43, 36, 22, 95,
  39, 28, 6, 63, 76, 1, 53, 56, 62, 74, 98, 45, 40, 30, 10, 71,
  92, 33, 16, 83, 15, 81, 11, 73, 96, 41, 32, 14, 79, 7, 65, 80,
  9, 69, 88, 25]

def rs : List (Nat × Nat) := [
  (83, 13), (31, 12), (1, 11), (1, 7), (1, 6), (8, 3)]

def cfg : Pilot.SegP.Cfg := [
  (50, 30, 9, 1, 0, [
    (0, 0, false), (100, 0, false), (51, 1, false), (49, 1, false), (52, 2, false), (48, 2, false),
    (54, 3, false), (46, 3, false), (58, 4, false), (42, 4, false), (66, 5, false), (34, 5, false),
    (82, 6, false), (18, 6, false), (13, 7, false), (87, 7, false), (77, 8, false), (23, 8, false),
    (3, 9, false), (97, 9, false), (57, 10, false), (43, 10, false), (64, 11, false), (36, 11, false),
    (78, 12, false), (22, 12, false), (5, 13, false), (95, 13, false), (61, 14, false), (39, 14, false),
    (72, 15, false), (28, 15, false), (94, 16, false), (6, 16, false), (37, 17, false), (63, 17, false),
    (24, 18, false), (76, 18, false), (99, 19, false), (1, 19, false), (47, 20, false), (53, 20, false),
    (44, 21, false), (56, 21, false), (38, 22, false), (62, 22, false), (26, 23, false), (74, 23, false),
    (2, 24, false), (98, 24, false), (55, 25, false), (45, 25, false), (60, 26, false), (40, 26, false),
    (70, 27, false), (30, 27, false), (90, 28, false), (10, 28, false), (29, 29, false), (71, 29, false),
    (8, 30, false), (92, 30, false), (67, 31, false), (33, 31, false), (84, 32, false), (16, 32, false),
    (17, 33, false), (83, 33, false), (85, 34, false), (15, 34, false), (19, 35, false), (81, 35, false),
    (89, 36, false), (11, 36, false), (27, 37, false), (73, 37, false), (4, 38, false), (96, 38, false),
    (59, 39, false), (41, 39, false), (68, 40, false), (32, 40, false), (86, 41, false), (14, 41, false),
    (21, 42, false), (79, 42, false), (93, 43, false), (7, 43, false), (35, 44, false), (65, 44, false),
    (20, 45, false), (80, 45, false), (91, 46, false), (9, 46, false), (31, 47, false), (69, 47, false),
    (12, 48, false), (88, 48, false), (75, 49, false), (25, 49, false)]),
  (50, 27, 9, 0, 1, [
    (0, 0, false), (100, 0, true), (51, 1, false), (49, 1, true), (52, 2, false), (48, 2, true),
    (54, 3, false), (46, 3, true), (58, 4, false), (42, 4, true), (66, 5, false), (34, 5, true),
    (82, 6, false), (18, 6, true), (13, 7, false), (87, 7, true), (77, 8, false), (23, 8, true),
    (3, 9, false), (97, 9, true), (57, 10, false), (43, 10, true), (64, 11, false), (36, 11, true),
    (78, 12, false), (22, 12, true), (5, 13, false), (95, 13, true), (61, 14, false), (39, 14, true),
    (72, 15, false), (28, 15, true), (94, 16, false), (6, 16, true), (37, 17, false), (63, 17, true),
    (24, 18, false), (76, 18, true), (99, 19, false), (1, 19, true), (47, 20, false), (53, 20, true),
    (44, 21, false), (56, 21, true), (38, 22, false), (62, 22, true), (26, 23, false), (74, 23, true),
    (2, 24, false), (98, 24, true), (55, 25, false), (45, 25, true), (60, 26, false), (40, 26, true),
    (70, 27, false), (30, 27, true), (90, 28, false), (10, 28, true), (29, 29, false), (71, 29, true),
    (8, 30, false), (92, 30, true), (67, 31, false), (33, 31, true), (84, 32, false), (16, 32, true),
    (17, 33, false), (83, 33, true), (85, 34, false), (15, 34, true), (19, 35, false), (81, 35, true),
    (89, 36, false), (11, 36, true), (27, 37, false), (73, 37, true), (4, 38, false), (96, 38, true),
    (59, 39, false), (41, 39, true), (68, 40, false), (32, 40, true), (86, 41, false), (14, 41, true),
    (21, 42, false), (79, 42, true), (93, 43, false), (7, 43, true), (35, 44, false), (65, 44, true),
    (20, 45, false), (80, 45, true), (91, 46, false), (9, 46, true), (31, 47, false), (69, 47, true),
    (12, 48, false), (88, 48, true), (75, 49, false), (25, 49, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 101 seed 1000000001 59803 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 2850 h v

end

end Pilot.Q101

namespace Pilot.S101
open Pilot.Q101

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,179409,?_,?_⟩, ⟨13,0,0,187600,?_,?_⟩, ⟨13,0,0,195791,?_,?_⟩, ⟨13,0,0,203982,?_,?_⟩,
    ⟨13,0,0,212173,?_,?_⟩, ⟨13,0,0,220364,?_,?_⟩, ⟨13,0,0,228555,?_,?_⟩, ⟨13,0,0,236746,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,244937,?_,?_⟩, ⟨13,0,0,253128,?_,?_⟩, ⟨13,0,0,261319,?_,?_⟩, ⟨13,0,0,269510,?_,?_⟩,
    ⟨13,0,0,277701,?_,?_⟩, ⟨13,0,0,285892,?_,?_⟩, ⟨13,0,0,294083,?_,?_⟩, ⟨13,0,0,302274,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,310465,?_,?_⟩, ⟨13,0,0,318656,?_,?_⟩, ⟨13,0,0,326847,?_,?_⟩, ⟨13,0,0,335038,?_,?_⟩,
    ⟨13,0,0,343229,?_,?_⟩, ⟨13,0,0,351420,?_,?_⟩, ⟨13,0,0,359611,?_,?_⟩, ⟨13,0,0,367802,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,375993,?_,?_⟩, ⟨13,0,0,384184,?_,?_⟩, ⟨13,0,0,392375,?_,?_⟩, ⟨13,0,0,400566,?_,?_⟩,
    ⟨13,0,0,408757,?_,?_⟩, ⟨13,0,0,416948,?_,?_⟩, ⟨13,0,0,425139,?_,?_⟩, ⟨13,0,0,433330,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,441521,?_,?_⟩, ⟨13,0,0,449712,?_,?_⟩, ⟨13,0,0,457903,?_,?_⟩, ⟨13,0,0,466094,?_,?_⟩,
    ⟨13,0,0,474285,?_,?_⟩, ⟨13,0,0,482476,?_,?_⟩, ⟨13,0,0,490667,?_,?_⟩, ⟨13,0,0,498858,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,507049,?_,?_⟩, ⟨13,0,0,515240,?_,?_⟩, ⟨13,0,0,523431,?_,?_⟩, ⟨13,0,0,531622,?_,?_⟩,
    ⟨13,0,0,539813,?_,?_⟩, ⟨13,0,0,548004,?_,?_⟩, ⟨13,0,0,556195,?_,?_⟩, ⟨13,0,0,564386,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,572577,?_,?_⟩, ⟨13,0,0,580768,?_,?_⟩, ⟨13,0,0,588959,?_,?_⟩, ⟨13,0,0,597150,?_,?_⟩,
    ⟨13,0,0,605341,?_,?_⟩, ⟨13,0,0,613532,?_,?_⟩, ⟨13,0,0,621723,?_,?_⟩, ⟨13,0,0,629914,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,638105,?_,?_⟩, ⟨13,0,0,646296,?_,?_⟩, ⟨13,0,0,654487,?_,?_⟩, ⟨13,0,0,662678,?_,?_⟩,
    ⟨13,0,0,670869,?_,?_⟩, ⟨13,0,0,679060,?_,?_⟩, ⟨13,0,0,687251,?_,?_⟩, ⟨13,0,0,695442,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,703633,?_,?_⟩, ⟨13,0,0,711824,?_,?_⟩, ⟨13,0,0,720015,?_,?_⟩, ⟨13,0,0,728206,?_,?_⟩,
    ⟨13,0,0,736397,?_,?_⟩, ⟨13,0,0,744588,?_,?_⟩, ⟨13,0,0,752779,?_,?_⟩, ⟨13,1,0,760970,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,1,1,769161,?_,?_⟩, ⟨13,1,1,777352,?_,?_⟩, ⟨13,1,1,785543,?_,?_⟩, ⟨13,2,1,793734,?_,?_⟩,
    ⟨13,2,2,801925,?_,?_⟩, ⟨13,2,2,810116,?_,?_⟩, ⟨13,2,2,818307,?_,?_⟩, ⟨13,3,3,826498,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,3,4,834689,?_,?_⟩, ⟨13,3,4,842880,?_,?_⟩, ⟨13,3,5,851071,?_,?_⟩, ⟨12,3,6,859262,?_,?_⟩,
    ⟨12,4,7,863357,?_,?_⟩, ⟨12,4,8,867452,?_,?_⟩, ⟨12,4,8,871547,?_,?_⟩, ⟨12,4,9,875642,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,10,879737,?_,?_⟩, ⟨12,4,11,883832,?_,?_⟩, ⟨12,4,12,887927,?_,?_⟩, ⟨12,4,13,892022,?_,?_⟩,
    ⟨12,5,14,896117,?_,?_⟩, ⟨12,5,16,900212,?_,?_⟩, ⟨12,5,17,904307,?_,?_⟩, ⟨12,5,19,908402,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,21,912497,?_,?_⟩, ⟨12,5,23,916592,?_,?_⟩, ⟨12,5,25,920687,?_,?_⟩, ⟨12,5,27,924782,?_,?_⟩,
    ⟨12,6,29,928877,?_,?_⟩, ⟨12,6,32,932972,?_,?_⟩, ⟨12,6,35,937067,?_,?_⟩, ⟨12,6,38,941162,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,41,945257,?_,?_⟩, ⟨12,6,45,949352,?_,?_⟩, ⟨12,6,49,953447,?_,?_⟩, ⟨12,6,54,957542,?_,?_⟩,
    ⟨12,7,59,961637,?_,?_⟩, ⟨12,7,64,965732,?_,?_⟩, ⟨12,7,64,969827,?_,?_⟩, ⟨12,7,64,973922,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,64,978017,?_,?_⟩, ⟨12,7,64,982112,?_,?_⟩, ⟨11,7,64,986207,?_,?_⟩, ⟨7,7,64,988254,?_,?_⟩,
    ⟨6,7,64,988381,?_,?_⟩, ⟨3,7,64,988444,?_,?_⟩, ⟨3,7,64,988451,?_,?_⟩, ⟨3,7,64,988458,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨3,7,64,988465,?_,?_⟩, ⟨3,7,64,988472,?_,?_⟩, ⟨3,7,64,988479,?_,?_⟩, ⟨3,7,64,988486,?_,?_⟩,
    ⟨3,7,64,988493,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s101 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120].flatten

def l101 : List Nat := s101.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok101 : s101.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S101

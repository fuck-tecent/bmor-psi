import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 97, R = 16560. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q97

noncomputable section

def seed : Nat := 1461531055936913074426844825008200261126062239317

def us : List Nat := [
  0, 2, 12, 62, 21, 10, 52, 68, 51, 63, 26, 35, 80, 14, 72, 71,
  66, 41, 13, 67, 46, 38, 95, 89, 59, 6, 32, 65, 36, 85, 39, 3,
  17, 87, 49, 53, 73, 76, 91, 69, 56, 88, 54, 78, 4, 22, 15, 77,
  96, 94, 84, 34, 75, 86, 44, 28, 45, 33, 70, 61, 16, 82, 24, 25,
  30, 55, 83, 29, 50, 58, 1, 7, 37, 90, 64, 31, 60, 11, 57, 93,
  79, 9, 47, 43, 23, 20, 5, 27, 40, 8, 42, 18, 92, 74, 81, 19]

def rs : List (Nat × Nat) := [
  (87, 13), (31, 12), (1, 11), (1, 10), (2, 4), (2, 3)]

def cfg : Pilot.SegP.Cfg := [
  (48, 30, 9, 1, 0, [
    (0, 0, false), (96, 0, false), (2, 1, false), (94, 1, false), (12, 2, false), (84, 2, false),
    (62, 3, false), (34, 3, false), (21, 4, false), (75, 4, false), (10, 5, false), (86, 5, false),
    (52, 6, false), (44, 6, false), (68, 7, false), (28, 7, false), (51, 8, false), (45, 8, false),
    (63, 9, false), (33, 9, false), (26, 10, false), (70, 10, false), (35, 11, false), (61, 11, false),
    (80, 12, false), (16, 12, false), (14, 13, false), (82, 13, false), (72, 14, false), (24, 14, false),
    (71, 15, false), (25, 15, false), (66, 16, false), (30, 16, false), (41, 17, false), (55, 17, false),
    (13, 18, false), (83, 18, false), (67, 19, false), (29, 19, false), (46, 20, false), (50, 20, false),
    (38, 21, false), (58, 21, false), (95, 22, false), (1, 22, false), (89, 23, false), (7, 23, false),
    (59, 24, false), (37, 24, false), (6, 25, false), (90, 25, false), (32, 26, false), (64, 26, false),
    (65, 27, false), (31, 27, false), (36, 28, false), (60, 28, false), (85, 29, false), (11, 29, false),
    (39, 30, false), (57, 30, false), (3, 31, false), (93, 31, false), (17, 32, false), (79, 32, false),
    (87, 33, false), (9, 33, false), (49, 34, false), (47, 34, false), (53, 35, false), (43, 35, false),
    (73, 36, false), (23, 36, false), (76, 37, false), (20, 37, false), (91, 38, false), (5, 38, false),
    (69, 39, false), (27, 39, false), (56, 40, false), (40, 40, false), (88, 41, false), (8, 41, false),
    (54, 42, false), (42, 42, false), (78, 43, false), (18, 43, false), (4, 44, false), (92, 44, false),
    (22, 45, false), (74, 45, false), (15, 46, false), (81, 46, false), (77, 47, false), (19, 47, false)]),
  (48, 27, 9, 0, 1, [
    (0, 0, false), (96, 0, true), (2, 1, false), (94, 1, true), (12, 2, false), (84, 2, true),
    (62, 3, false), (34, 3, true), (21, 4, false), (75, 4, true), (10, 5, false), (86, 5, true),
    (52, 6, false), (44, 6, true), (68, 7, false), (28, 7, true), (51, 8, false), (45, 8, true),
    (63, 9, false), (33, 9, true), (26, 10, false), (70, 10, true), (35, 11, false), (61, 11, true),
    (80, 12, false), (16, 12, true), (14, 13, false), (82, 13, true), (72, 14, false), (24, 14, true),
    (71, 15, false), (25, 15, true), (66, 16, false), (30, 16, true), (41, 17, false), (55, 17, true),
    (13, 18, false), (83, 18, true), (67, 19, false), (29, 19, true), (46, 20, false), (50, 20, true),
    (38, 21, false), (58, 21, true), (95, 22, false), (1, 22, true), (89, 23, false), (7, 23, true),
    (59, 24, false), (37, 24, true), (6, 25, false), (90, 25, true), (32, 26, false), (64, 26, true),
    (65, 27, false), (31, 27, true), (36, 28, false), (60, 28, true), (85, 29, false), (11, 29, true),
    (39, 30, false), (57, 30, true), (3, 31, false), (93, 31, true), (17, 32, false), (79, 32, true),
    (87, 33, false), (9, 33, true), (49, 34, false), (47, 34, true), (53, 35, false), (43, 35, true),
    (73, 36, false), (23, 36, true), (76, 37, false), (20, 37, true), (91, 38, false), (5, 38, true),
    (69, 39, false), (27, 39, true), (56, 40, false), (40, 40, true), (88, 41, false), (8, 41, true),
    (54, 42, false), (42, 42, true), (78, 43, false), (18, 43, true), (4, 44, false), (92, 44, true),
    (22, 45, false), (74, 45, true), (15, 46, false), (81, 46, true), (77, 47, false), (19, 47, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 97 seed 1000000001 62285 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 2736 h v

end

end Pilot.Q97

namespace Pilot.S97
open Pilot.Q97

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,186856,?_,?_⟩, ⟨13,0,0,195047,?_,?_⟩, ⟨13,0,0,203238,?_,?_⟩, ⟨13,0,0,211429,?_,?_⟩,
    ⟨13,0,0,219620,?_,?_⟩, ⟨13,0,0,227811,?_,?_⟩, ⟨13,0,0,236002,?_,?_⟩, ⟨13,0,0,244193,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,252384,?_,?_⟩, ⟨13,0,0,260575,?_,?_⟩, ⟨13,0,0,268766,?_,?_⟩, ⟨13,0,0,276957,?_,?_⟩,
    ⟨13,0,0,285148,?_,?_⟩, ⟨13,0,0,293339,?_,?_⟩, ⟨13,0,0,301530,?_,?_⟩, ⟨13,0,0,309721,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,317912,?_,?_⟩, ⟨13,0,0,326103,?_,?_⟩, ⟨13,0,0,334294,?_,?_⟩, ⟨13,0,0,342485,?_,?_⟩,
    ⟨13,0,0,350676,?_,?_⟩, ⟨13,0,0,358867,?_,?_⟩, ⟨13,0,0,367058,?_,?_⟩, ⟨13,0,0,375249,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,383440,?_,?_⟩, ⟨13,0,0,391631,?_,?_⟩, ⟨13,0,0,399822,?_,?_⟩, ⟨13,0,0,408013,?_,?_⟩,
    ⟨13,0,0,416204,?_,?_⟩, ⟨13,0,0,424395,?_,?_⟩, ⟨13,0,0,432586,?_,?_⟩, ⟨13,0,0,440777,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,448968,?_,?_⟩, ⟨13,0,0,457159,?_,?_⟩, ⟨13,0,0,465350,?_,?_⟩, ⟨13,0,0,473541,?_,?_⟩,
    ⟨13,0,0,481732,?_,?_⟩, ⟨13,0,0,489923,?_,?_⟩, ⟨13,0,0,498114,?_,?_⟩, ⟨13,0,0,506305,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,514496,?_,?_⟩, ⟨13,0,0,522687,?_,?_⟩, ⟨13,0,0,530878,?_,?_⟩, ⟨13,0,0,539069,?_,?_⟩,
    ⟨13,0,0,547260,?_,?_⟩, ⟨13,0,0,555451,?_,?_⟩, ⟨13,0,0,563642,?_,?_⟩, ⟨13,0,0,571833,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,580024,?_,?_⟩, ⟨13,0,0,588215,?_,?_⟩, ⟨13,0,0,596406,?_,?_⟩, ⟨13,0,0,604597,?_,?_⟩,
    ⟨13,0,0,612788,?_,?_⟩, ⟨13,0,0,620979,?_,?_⟩, ⟨13,0,0,629170,?_,?_⟩, ⟨13,0,0,637361,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,645552,?_,?_⟩, ⟨13,0,0,653743,?_,?_⟩, ⟨13,0,0,661934,?_,?_⟩, ⟨13,0,0,670125,?_,?_⟩,
    ⟨13,0,0,678316,?_,?_⟩, ⟨13,0,0,686507,?_,?_⟩, ⟨13,0,0,694698,?_,?_⟩, ⟨13,0,0,702889,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,711080,?_,?_⟩, ⟨13,0,0,719271,?_,?_⟩, ⟨13,0,0,727462,?_,?_⟩, ⟨13,0,0,735653,?_,?_⟩,
    ⟨13,0,0,743844,?_,?_⟩, ⟨13,0,0,752035,?_,?_⟩, ⟨13,0,0,760226,?_,?_⟩, ⟨13,0,0,768417,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,776608,?_,?_⟩, ⟨13,0,0,784799,?_,?_⟩, ⟨13,1,0,792990,?_,?_⟩, ⟨13,1,1,801181,?_,?_⟩,
    ⟨13,1,1,809372,?_,?_⟩, ⟨13,1,1,817563,?_,?_⟩, ⟨13,2,1,825754,?_,?_⟩, ⟨13,2,2,833945,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,2,2,842136,?_,?_⟩, ⟨13,2,2,850327,?_,?_⟩, ⟨13,2,3,858518,?_,?_⟩, ⟨13,3,3,866709,?_,?_⟩,
    ⟨13,3,4,874900,?_,?_⟩, ⟨13,3,5,883091,?_,?_⟩, ⟨13,3,6,891282,?_,?_⟩, ⟨12,4,7,899473,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,8,903568,?_,?_⟩, ⟨12,4,8,907663,?_,?_⟩, ⟨12,4,9,911758,?_,?_⟩, ⟨12,4,10,915853,?_,?_⟩,
    ⟨12,4,11,919948,?_,?_⟩, ⟨12,4,12,924043,?_,?_⟩, ⟨12,4,13,928138,?_,?_⟩, ⟨12,4,14,932233,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,15,936328,?_,?_⟩, ⟨12,5,17,940423,?_,?_⟩, ⟨12,5,18,944518,?_,?_⟩, ⟨12,5,20,948613,?_,?_⟩,
    ⟨12,5,22,952708,?_,?_⟩, ⟨12,5,24,956803,?_,?_⟩, ⟨12,5,26,960898,?_,?_⟩, ⟨12,5,28,964993,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,30,969088,?_,?_⟩, ⟨12,6,33,973183,?_,?_⟩, ⟨12,6,36,977278,?_,?_⟩, ⟨12,6,39,981373,?_,?_⟩,
    ⟨12,6,42,985468,?_,?_⟩, ⟨12,6,46,989563,?_,?_⟩, ⟨12,6,50,993658,?_,?_⟩, ⟨12,6,54,997753,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,59,1001848,?_,?_⟩, ⟨12,7,64,1005943,?_,?_⟩, ⟨12,7,64,1010038,?_,?_⟩, ⟨12,7,64,1014133,?_,?_⟩,
    ⟨12,7,64,1018228,?_,?_⟩, ⟨12,7,64,1022323,?_,?_⟩, ⟨11,7,64,1026418,?_,?_⟩, ⟨10,7,64,1028465,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨4,7,64,1029488,?_,?_⟩, ⟨4,7,64,1029503,?_,?_⟩, ⟨3,7,64,1029518,?_,?_⟩, ⟨3,7,64,1029525,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s97 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120].flatten

def l97 : List Nat := s97.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok97 : s97.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S97

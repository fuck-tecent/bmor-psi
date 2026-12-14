import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 103, R = 15589. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q103

noncomputable section

def seed : Nat := 1461532888368232528442181518672339255246879063607

def us : List Nat := [
  0, 2, 12, 62, 3, 17, 87, 25, 24, 19, 97, 75, 68, 33, 64, 13,
  67, 28, 39, 94, 60, 96, 70, 43, 11, 57, 81, 98, 80, 93, 55, 71,
  48, 36, 79, 88, 30, 49, 41, 1, 7, 37, 84, 10, 52, 56, 76, 73,
  58, 86, 20, 102, 100, 90, 40, 99, 85, 15, 77, 78, 83, 5, 27, 34,
  69, 38, 89, 35, 74, 63, 8, 42, 6, 32, 59, 91, 45, 21, 4, 22,
  9, 47, 31, 54, 66, 23, 14, 72, 53, 61, 101, 95, 65, 18, 92, 50,
  46, 26, 29, 44, 16, 82]

def rs : List (Nat × Nat) := [
  (82, 13), (29, 12), (1, 11), (1, 9), (1, 8), (5, 3)]

def cfg : Pilot.SegP.Cfg := [
  (51, 30, 9, 1, 0, [
    (0, 0, false), (102, 0, false), (2, 1, false), (100, 1, false), (12, 2, false), (90, 2, false),
    (62, 3, false), (40, 3, false), (3, 4, false), (99, 4, false), (17, 5, false), (85, 5, false),
    (87, 6, false), (15, 6, false), (25, 7, false), (77, 7, false), (24, 8, false), (78, 8, false),
    (19, 9, false), (83, 9, false), (97, 10, false), (5, 10, false), (75, 11, false), (27, 11, false),
    (68, 12, false), (34, 12, false), (33, 13, false), (69, 13, false), (64, 14, false), (38, 14, false),
    (13, 15, false), (89, 15, false), (67, 16, false), (35, 16, false), (28, 17, false), (74, 17, false),
    (39, 18, false), (63, 18, false), (94, 19, false), (8, 19, false), (60, 20, false), (42, 20, false),
    (96, 21, false), (6, 21, false), (70, 22, false), (32, 22, false), (43, 23, false), (59, 23, false),
    (11, 24, false), (91, 24, false), (57, 25, false), (45, 25, false), (81, 26, false), (21, 26, false),
    (98, 27, false), (4, 27, false), (80, 28, false), (22, 28, false), (93, 29, false), (9, 29, false),
    (55, 30, false), (47, 30, false), (71, 31, false), (31, 31, false), (48, 32, false), (54, 32, false),
    (36, 33, false), (66, 33, false), (79, 34, false), (23, 34, false), (88, 35, false), (14, 35, false),
    (30, 36, false), (72, 36, false), (49, 37, false), (53, 37, false), (41, 38, false), (61, 38, false),
    (1, 39, false), (101, 39, false), (7, 40, false), (95, 40, false), (37, 41, false), (65, 41, false),
    (84, 42, false), (18, 42, false), (10, 43, false), (92, 43, false), (52, 44, false), (50, 44, false),
    (56, 45, false), (46, 45, false), (76, 46, false), (26, 46, false), (73, 47, false), (29, 47, false),
    (58, 48, false), (44, 48, false), (86, 49, false), (16, 49, false), (20, 50, false), (82, 50, false)]),
  (51, 27, 9, 0, 1, [
    (0, 0, false), (102, 0, true), (2, 1, false), (100, 1, true), (12, 2, false), (90, 2, true),
    (62, 3, false), (40, 3, true), (3, 4, false), (99, 4, true), (17, 5, false), (85, 5, true),
    (87, 6, false), (15, 6, true), (25, 7, false), (77, 7, true), (24, 8, false), (78, 8, true),
    (19, 9, false), (83, 9, true), (97, 10, false), (5, 10, true), (75, 11, false), (27, 11, true),
    (68, 12, false), (34, 12, true), (33, 13, false), (69, 13, true), (64, 14, false), (38, 14, true),
    (13, 15, false), (89, 15, true), (67, 16, false), (35, 16, true), (28, 17, false), (74, 17, true),
    (39, 18, false), (63, 18, true), (94, 19, false), (8, 19, true), (60, 20, false), (42, 20, true),
    (96, 21, false), (6, 21, true), (70, 22, false), (32, 22, true), (43, 23, false), (59, 23, true),
    (11, 24, false), (91, 24, true), (57, 25, false), (45, 25, true), (81, 26, false), (21, 26, true),
    (98, 27, false), (4, 27, true), (80, 28, false), (22, 28, true), (93, 29, false), (9, 29, true),
    (55, 30, false), (47, 30, true), (71, 31, false), (31, 31, true), (48, 32, false), (54, 32, true),
    (36, 33, false), (66, 33, true), (79, 34, false), (23, 34, true), (88, 35, false), (14, 35, true),
    (30, 36, false), (72, 36, true), (49, 37, false), (53, 37, true), (41, 38, false), (61, 38, true),
    (1, 39, false), (101, 39, true), (7, 40, false), (95, 40, true), (37, 41, false), (65, 41, true),
    (84, 42, false), (18, 42, true), (10, 43, false), (92, 43, true), (52, 44, false), (50, 44, true),
    (56, 45, false), (46, 45, true), (76, 46, false), (26, 46, true), (73, 47, false), (29, 47, true),
    (58, 48, false), (44, 48, true), (86, 49, false), (16, 49, true), (20, 50, false), (82, 50, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 103 seed 1000000001 58633 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 2907 h v

end

end Pilot.Q103

namespace Pilot.S103
open Pilot.Q103

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,175900,?_,?_⟩, ⟨13,0,0,184091,?_,?_⟩, ⟨13,0,0,192282,?_,?_⟩, ⟨13,0,0,200473,?_,?_⟩,
    ⟨13,0,0,208664,?_,?_⟩, ⟨13,0,0,216855,?_,?_⟩, ⟨13,0,0,225046,?_,?_⟩, ⟨13,0,0,233237,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,241428,?_,?_⟩, ⟨13,0,0,249619,?_,?_⟩, ⟨13,0,0,257810,?_,?_⟩, ⟨13,0,0,266001,?_,?_⟩,
    ⟨13,0,0,274192,?_,?_⟩, ⟨13,0,0,282383,?_,?_⟩, ⟨13,0,0,290574,?_,?_⟩, ⟨13,0,0,298765,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,306956,?_,?_⟩, ⟨13,0,0,315147,?_,?_⟩, ⟨13,0,0,323338,?_,?_⟩, ⟨13,0,0,331529,?_,?_⟩,
    ⟨13,0,0,339720,?_,?_⟩, ⟨13,0,0,347911,?_,?_⟩, ⟨13,0,0,356102,?_,?_⟩, ⟨13,0,0,364293,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,372484,?_,?_⟩, ⟨13,0,0,380675,?_,?_⟩, ⟨13,0,0,388866,?_,?_⟩, ⟨13,0,0,397057,?_,?_⟩,
    ⟨13,0,0,405248,?_,?_⟩, ⟨13,0,0,413439,?_,?_⟩, ⟨13,0,0,421630,?_,?_⟩, ⟨13,0,0,429821,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,438012,?_,?_⟩, ⟨13,0,0,446203,?_,?_⟩, ⟨13,0,0,454394,?_,?_⟩, ⟨13,0,0,462585,?_,?_⟩,
    ⟨13,0,0,470776,?_,?_⟩, ⟨13,0,0,478967,?_,?_⟩, ⟨13,0,0,487158,?_,?_⟩, ⟨13,0,0,495349,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,503540,?_,?_⟩, ⟨13,0,0,511731,?_,?_⟩, ⟨13,0,0,519922,?_,?_⟩, ⟨13,0,0,528113,?_,?_⟩,
    ⟨13,0,0,536304,?_,?_⟩, ⟨13,0,0,544495,?_,?_⟩, ⟨13,0,0,552686,?_,?_⟩, ⟨13,0,0,560877,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,569068,?_,?_⟩, ⟨13,0,0,577259,?_,?_⟩, ⟨13,0,0,585450,?_,?_⟩, ⟨13,0,0,593641,?_,?_⟩,
    ⟨13,0,0,601832,?_,?_⟩, ⟨13,0,0,610023,?_,?_⟩, ⟨13,0,0,618214,?_,?_⟩, ⟨13,0,0,626405,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,634596,?_,?_⟩, ⟨13,0,0,642787,?_,?_⟩, ⟨13,0,0,650978,?_,?_⟩, ⟨13,0,0,659169,?_,?_⟩,
    ⟨13,0,0,667360,?_,?_⟩, ⟨13,0,0,675551,?_,?_⟩, ⟨13,0,0,683742,?_,?_⟩, ⟨13,0,0,691933,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,700124,?_,?_⟩, ⟨13,0,0,708315,?_,?_⟩, ⟨13,0,0,716506,?_,?_⟩, ⟨13,0,0,724697,?_,?_⟩,
    ⟨13,0,0,732888,?_,?_⟩, ⟨13,0,0,741079,?_,?_⟩, ⟨13,1,0,749270,?_,?_⟩, ⟨13,1,1,757461,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,1,1,765652,?_,?_⟩, ⟨13,1,1,773843,?_,?_⟩, ⟨13,2,1,782034,?_,?_⟩, ⟨13,2,2,790225,?_,?_⟩,
    ⟨13,2,2,798416,?_,?_⟩, ⟨13,2,3,806607,?_,?_⟩, ⟨13,3,3,814798,?_,?_⟩, ⟨13,3,4,822989,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,3,5,831180,?_,?_⟩, ⟨13,3,6,839371,?_,?_⟩, ⟨12,4,7,847562,?_,?_⟩, ⟨12,4,8,851657,?_,?_⟩,
    ⟨12,4,9,855752,?_,?_⟩, ⟨12,4,10,859847,?_,?_⟩, ⟨12,4,10,863942,?_,?_⟩, ⟨12,4,11,868037,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,13,872132,?_,?_⟩, ⟨12,4,14,876227,?_,?_⟩, ⟨12,5,15,880322,?_,?_⟩, ⟨12,5,16,884417,?_,?_⟩,
    ⟨12,5,18,888512,?_,?_⟩, ⟨12,5,20,892607,?_,?_⟩, ⟨12,5,22,896702,?_,?_⟩, ⟨12,5,24,900797,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,26,904892,?_,?_⟩, ⟨12,5,28,908987,?_,?_⟩, ⟨12,6,31,913082,?_,?_⟩, ⟨12,6,34,917177,?_,?_⟩,
    ⟨12,6,37,921272,?_,?_⟩, ⟨12,6,40,925367,?_,?_⟩, ⟨12,6,44,929462,?_,?_⟩, ⟨12,6,48,933557,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,52,937652,?_,?_⟩, ⟨12,6,57,941747,?_,?_⟩, ⟨12,7,63,945842,?_,?_⟩, ⟨12,7,64,949937,?_,?_⟩,
    ⟨12,7,64,954032,?_,?_⟩, ⟨12,7,64,958127,?_,?_⟩, ⟨12,7,64,962222,?_,?_⟩, ⟨11,7,64,966317,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨9,7,64,968364,?_,?_⟩, ⟨8,7,64,968875,?_,?_⟩, ⟨3,7,64,969130,?_,?_⟩, ⟨3,7,64,969137,?_,?_⟩,
    ⟨3,7,64,969144,?_,?_⟩, ⟨3,7,64,969151,?_,?_⟩, ⟨3,7,64,969158,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s103 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112].flatten

def l103 : List Nat := s103.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok103 : s103.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S103

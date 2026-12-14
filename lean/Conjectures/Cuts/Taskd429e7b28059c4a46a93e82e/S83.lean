import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 83, R = 19503. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q83

noncomputable section

def seed : Nat := 1461526616635402184555357421398814050196934191313

def us : List Nat := [
  0, 42, 43, 45, 49, 57, 73, 22, 3, 48, 55, 69, 14, 70, 16, 74,
  24, 7, 56, 71, 18, 78, 32, 23, 5, 52, 63, 2, 46, 51, 61, 81,
  38, 35, 29, 17, 76, 28, 15, 72, 20, 82, 40, 39, 37, 33, 25, 9,
  60, 79, 34, 27, 13, 68, 12, 66, 8, 58, 75, 26, 11, 64, 4, 50,
  59, 77, 30, 19, 80, 36, 31, 21, 1, 44, 47, 53, 65, 6, 54, 67,
  10, 62]

def rs : List (Nat × Nat) := [
  (102, 13), (38, 12), (1, 10), (1, 8), (1, 4), (7, 3)]

def cfg : Pilot.SegP.Cfg := [
  (41, 30, 9, 1, 0, [
    (0, 0, false), (82, 0, false), (42, 1, false), (40, 1, false), (43, 2, false), (39, 2, false),
    (45, 3, false), (37, 3, false), (49, 4, false), (33, 4, false), (57, 5, false), (25, 5, false),
    (73, 6, false), (9, 6, false), (22, 7, false), (60, 7, false), (3, 8, false), (79, 8, false),
    (48, 9, false), (34, 9, false), (55, 10, false), (27, 10, false), (69, 11, false), (13, 11, false),
    (14, 12, false), (68, 12, false), (70, 13, false), (12, 13, false), (16, 14, false), (66, 14, false),
    (74, 15, false), (8, 15, false), (24, 16, false), (58, 16, false), (7, 17, false), (75, 17, false),
    (56, 18, false), (26, 18, false), (71, 19, false), (11, 19, false), (18, 20, false), (64, 20, false),
    (78, 21, false), (4, 21, false), (32, 22, false), (50, 22, false), (23, 23, false), (59, 23, false),
    (5, 24, false), (77, 24, false), (52, 25, false), (30, 25, false), (63, 26, false), (19, 26, false),
    (2, 27, false), (80, 27, false), (46, 28, false), (36, 28, false), (51, 29, false), (31, 29, false),
    (61, 30, false), (21, 30, false), (81, 31, false), (1, 31, false), (38, 32, false), (44, 32, false),
    (35, 33, false), (47, 33, false), (29, 34, false), (53, 34, false), (17, 35, false), (65, 35, false),
    (76, 36, false), (6, 36, false), (28, 37, false), (54, 37, false), (15, 38, false), (67, 38, false),
    (72, 39, false), (10, 39, false), (20, 40, false), (62, 40, false)]),
  (41, 27, 9, 0, 1, [
    (0, 0, false), (82, 0, true), (42, 1, false), (40, 1, true), (43, 2, false), (39, 2, true),
    (45, 3, false), (37, 3, true), (49, 4, false), (33, 4, true), (57, 5, false), (25, 5, true),
    (73, 6, false), (9, 6, true), (22, 7, false), (60, 7, true), (3, 8, false), (79, 8, true),
    (48, 9, false), (34, 9, true), (55, 10, false), (27, 10, true), (69, 11, false), (13, 11, true),
    (14, 12, false), (68, 12, true), (70, 13, false), (12, 13, true), (16, 14, false), (66, 14, true),
    (74, 15, false), (8, 15, true), (24, 16, false), (58, 16, true), (7, 17, false), (75, 17, true),
    (56, 18, false), (26, 18, true), (71, 19, false), (11, 19, true), (18, 20, false), (64, 20, true),
    (78, 21, false), (4, 21, true), (32, 22, false), (50, 22, true), (23, 23, false), (59, 23, true),
    (5, 24, false), (77, 24, true), (52, 25, false), (30, 25, true), (63, 26, false), (19, 26, true),
    (2, 27, false), (80, 27, true), (46, 28, false), (36, 28, true), (51, 29, false), (31, 29, true),
    (61, 30, false), (21, 30, true), (81, 31, false), (1, 31, true), (38, 32, false), (44, 32, true),
    (35, 33, false), (47, 33, true), (29, 34, false), (53, 34, true), (17, 35, false), (65, 35, true),
    (76, 36, false), (6, 36, true), (28, 37, false), (54, 37, true), (15, 38, false), (67, 38, true),
    (72, 39, false), (10, 39, true), (20, 40, false), (62, 40, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 83 seed 1000000001 73354 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 2337 h v

end

end Pilot.Q83

namespace Pilot.S83
open Pilot.Q83

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : {v : Nat // v = sg 13 0 0 220064} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b1 : {v : Nat // v = sg 13 0 0 228255} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b2 : {v : Nat // v = sg 13 0 0 236446} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b3 : {v : Nat // v = sg 13 0 0 244637} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b4 : {v : Nat // v = sg 13 0 0 252828} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b5 : {v : Nat // v = sg 13 0 0 261019} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b6 : {v : Nat // v = sg 13 0 0 269210} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b7 : {v : Nat // v = sg 13 0 0 277401} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : {v : Nat // v = sg 13 0 0 285592} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b9 : {v : Nat // v = sg 13 0 0 293783} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b10 : {v : Nat // v = sg 13 0 0 301974} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b11 : {v : Nat // v = sg 13 0 0 310165} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b12 : {v : Nat // v = sg 13 0 0 318356} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b13 : {v : Nat // v = sg 13 0 0 326547} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b14 : {v : Nat // v = sg 13 0 0 334738} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b15 : {v : Nat // v = sg 13 0 0 342929} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : {v : Nat // v = sg 13 0 0 351120} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b17 : {v : Nat // v = sg 13 0 0 359311} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b18 : {v : Nat // v = sg 13 0 0 367502} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b19 : {v : Nat // v = sg 13 0 0 375693} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b20 : {v : Nat // v = sg 13 0 0 383884} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b21 : {v : Nat // v = sg 13 0 0 392075} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b22 : {v : Nat // v = sg 13 0 0 400266} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b23 : {v : Nat // v = sg 13 0 0 408457} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : {v : Nat // v = sg 13 0 0 416648} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b25 : {v : Nat // v = sg 13 0 0 424839} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b26 : {v : Nat // v = sg 13 0 0 433030} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b27 : {v : Nat // v = sg 13 0 0 441221} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b28 : {v : Nat // v = sg 13 0 0 449412} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b29 : {v : Nat // v = sg 13 0 0 457603} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b30 : {v : Nat // v = sg 13 0 0 465794} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b31 : {v : Nat // v = sg 13 0 0 473985} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : {v : Nat // v = sg 13 0 0 482176} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b33 : {v : Nat // v = sg 13 0 0 490367} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b34 : {v : Nat // v = sg 13 0 0 498558} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b35 : {v : Nat // v = sg 13 0 0 506749} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b36 : {v : Nat // v = sg 13 0 0 514940} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b37 : {v : Nat // v = sg 13 0 0 523131} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b38 : {v : Nat // v = sg 13 0 0 531322} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b39 : {v : Nat // v = sg 13 0 0 539513} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : {v : Nat // v = sg 13 0 0 547704} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b41 : {v : Nat // v = sg 13 0 0 555895} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b42 : {v : Nat // v = sg 13 0 0 564086} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b43 : {v : Nat // v = sg 13 0 0 572277} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b44 : {v : Nat // v = sg 13 0 0 580468} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b45 : {v : Nat // v = sg 13 0 0 588659} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b46 : {v : Nat // v = sg 13 0 0 596850} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b47 : {v : Nat // v = sg 13 0 0 605041} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : {v : Nat // v = sg 13 0 0 613232} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b49 : {v : Nat // v = sg 13 0 0 621423} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b50 : {v : Nat // v = sg 13 0 0 629614} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b51 : {v : Nat // v = sg 13 0 0 637805} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b52 : {v : Nat // v = sg 13 0 0 645996} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b53 : {v : Nat // v = sg 13 0 0 654187} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b54 : {v : Nat // v = sg 13 0 0 662378} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b55 : {v : Nat // v = sg 13 0 0 670569} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : {v : Nat // v = sg 13 0 0 678760} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b57 : {v : Nat // v = sg 13 0 0 686951} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b58 : {v : Nat // v = sg 13 0 0 695142} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b59 : {v : Nat // v = sg 13 0 0 703333} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b60 : {v : Nat // v = sg 13 0 0 711524} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b61 : {v : Nat // v = sg 13 0 0 719715} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b62 : {v : Nat // v = sg 13 0 0 727906} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b63 : {v : Nat // v = sg 13 0 0 736097} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : {v : Nat // v = sg 13 0 0 744288} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b65 : {v : Nat // v = sg 13 0 0 752479} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b66 : {v : Nat // v = sg 13 0 0 760670} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b67 : {v : Nat // v = sg 13 0 0 768861} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b68 : {v : Nat // v = sg 13 0 0 777052} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b69 : {v : Nat // v = sg 13 0 0 785243} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b70 : {v : Nat // v = sg 13 0 0 793434} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b71 : {v : Nat // v = sg 13 0 0 801625} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : {v : Nat // v = sg 13 0 0 809816} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b73 : {v : Nat // v = sg 13 0 0 818007} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b74 : {v : Nat // v = sg 13 0 0 826198} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b75 : {v : Nat // v = sg 13 0 0 834389} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b76 : {v : Nat // v = sg 13 0 0 842580} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b77 : {v : Nat // v = sg 13 0 0 850771} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b78 : {v : Nat // v = sg 13 0 0 858962} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b79 : {v : Nat // v = sg 13 0 0 867153} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : {v : Nat // v = sg 13 0 0 875344} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b81 : {v : Nat // v = sg 13 0 0 883535} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b82 : {v : Nat // v = sg 13 0 0 891726} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b83 : {v : Nat // v = sg 13 0 0 899917} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b84 : {v : Nat // v = sg 13 0 0 908108} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b85 : {v : Nat // v = sg 13 0 0 916299} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b86 : {v : Nat // v = sg 13 0 0 924490} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b87 : {v : Nat // v = sg 13 0 0 932681} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : {v : Nat // v = sg 13 1 0 940872} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b89 : {v : Nat // v = sg 13 1 1 949063} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b90 : {v : Nat // v = sg 13 1 1 957254} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b91 : {v : Nat // v = sg 13 1 1 965445} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b92 : {v : Nat // v = sg 13 1 1 973636} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b93 : {v : Nat // v = sg 13 2 2 981827} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b94 : {v : Nat // v = sg 13 2 2 990018} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b95 : {v : Nat // v = sg 13 2 2 998209} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : {v : Nat // v = sg 13 2 3 1006400} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b97 : {v : Nat // v = sg 13 3 3 1014591} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b98 : {v : Nat // v = sg 13 3 4 1022782} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b99 : {v : Nat // v = sg 13 3 4 1030973} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b100 : {v : Nat // v = sg 13 3 5 1039164} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b101 : {v : Nat // v = sg 13 3 6 1047355} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b102 : {v : Nat // v = sg 12 3 7 1055546} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b103 : {v : Nat // v = sg 12 4 7 1059641} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : {v : Nat // v = sg 12 4 8 1063736} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b105 : {v : Nat // v = sg 12 4 8 1067831} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b106 : {v : Nat // v = sg 12 4 9 1071926} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b107 : {v : Nat // v = sg 12 4 10 1076021} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b108 : {v : Nat // v = sg 12 4 10 1080116} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b109 : {v : Nat // v = sg 12 4 11 1084211} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b110 : {v : Nat // v = sg 12 4 12 1088306} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b111 : {v : Nat // v = sg 12 4 13 1092401} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : {v : Nat // v = sg 12 4 14 1096496} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b113 : {v : Nat // v = sg 12 5 15 1100591} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b114 : {v : Nat // v = sg 12 5 16 1104686} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b115 : {v : Nat // v = sg 12 5 17 1108781} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b116 : {v : Nat // v = sg 12 5 18 1112876} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b117 : {v : Nat // v = sg 12 5 20 1116971} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b118 : {v : Nat // v = sg 12 5 21 1121066} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b119 : {v : Nat // v = sg 12 5 23 1125161} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : {v : Nat // v = sg 12 5 24 1129256} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b121 : {v : Nat // v = sg 12 5 26 1133351} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b122 : {v : Nat // v = sg 12 5 28 1137446} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b123 : {v : Nat // v = sg 12 6 30 1141541} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b124 : {v : Nat // v = sg 12 6 32 1145636} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b125 : {v : Nat // v = sg 12 6 35 1149731} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b126 : {v : Nat // v = sg 12 6 37 1153826} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b127 : {v : Nat // v = sg 12 6 40 1157921} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b128 : {v : Nat // v = sg 12 6 43 1162016} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b129 : {v : Nat // v = sg 12 6 46 1166111} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b130 : {v : Nat // v = sg 12 6 50 1170206} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b131 : {v : Nat // v = sg 12 6 53 1174301} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b132 : {v : Nat // v = sg 12 6 57 1178396} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b133 : {v : Nat // v = sg 12 7 61 1182491} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b134 : {v : Nat // v = sg 12 7 64 1186586} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b135 : {v : Nat // v = sg 12 7 64 1190681} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b136 : {v : Nat // v = sg 12 7 64 1194776} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b137 : {v : Nat // v = sg 12 7 64 1198871} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b138 : {v : Nat // v = sg 12 7 64 1202966} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b139 : {v : Nat // v = sg 12 7 64 1207061} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b140 : {v : Nat // v = sg 10 7 64 1211156} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b141 : {v : Nat // v = sg 8 7 64 1212179} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b142 : {v : Nat // v = sg 4 7 64 1212434} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b143 : {v : Nat // v = sg 3 7 64 1212449} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b144 : {v : Nat // v = sg 3 7 64 1212456} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b145 : {v : Nat // v = sg 3 7 64 1212463} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b146 : {v : Nat // v = sg 3 7 64 1212470} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b147 : {v : Nat // v = sg 3 7 64 1212477} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b148 : {v : Nat // v = sg 3 7 64 1212484} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b149 : {v : Nat // v = sg 3 7 58 1212491} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

def s83 : List (Pilot.SegBox sg) := [
  ⟨_, _, _, _, b0⟩, ⟨_, _, _, _, b1⟩, ⟨_, _, _, _, b2⟩, ⟨_, _, _, _, b3⟩, ⟨_, _, _, _, b4⟩,
  ⟨_, _, _, _, b5⟩, ⟨_, _, _, _, b6⟩, ⟨_, _, _, _, b7⟩, ⟨_, _, _, _, b8⟩, ⟨_, _, _, _, b9⟩,
  ⟨_, _, _, _, b10⟩, ⟨_, _, _, _, b11⟩, ⟨_, _, _, _, b12⟩, ⟨_, _, _, _, b13⟩, ⟨_, _, _, _, b14⟩,
  ⟨_, _, _, _, b15⟩, ⟨_, _, _, _, b16⟩, ⟨_, _, _, _, b17⟩, ⟨_, _, _, _, b18⟩, ⟨_, _, _, _, b19⟩,
  ⟨_, _, _, _, b20⟩, ⟨_, _, _, _, b21⟩, ⟨_, _, _, _, b22⟩, ⟨_, _, _, _, b23⟩, ⟨_, _, _, _, b24⟩,
  ⟨_, _, _, _, b25⟩, ⟨_, _, _, _, b26⟩, ⟨_, _, _, _, b27⟩, ⟨_, _, _, _, b28⟩, ⟨_, _, _, _, b29⟩,
  ⟨_, _, _, _, b30⟩, ⟨_, _, _, _, b31⟩, ⟨_, _, _, _, b32⟩, ⟨_, _, _, _, b33⟩, ⟨_, _, _, _, b34⟩,
  ⟨_, _, _, _, b35⟩, ⟨_, _, _, _, b36⟩, ⟨_, _, _, _, b37⟩, ⟨_, _, _, _, b38⟩, ⟨_, _, _, _, b39⟩,
  ⟨_, _, _, _, b40⟩, ⟨_, _, _, _, b41⟩, ⟨_, _, _, _, b42⟩, ⟨_, _, _, _, b43⟩, ⟨_, _, _, _, b44⟩,
  ⟨_, _, _, _, b45⟩, ⟨_, _, _, _, b46⟩, ⟨_, _, _, _, b47⟩, ⟨_, _, _, _, b48⟩, ⟨_, _, _, _, b49⟩,
  ⟨_, _, _, _, b50⟩, ⟨_, _, _, _, b51⟩, ⟨_, _, _, _, b52⟩, ⟨_, _, _, _, b53⟩, ⟨_, _, _, _, b54⟩,
  ⟨_, _, _, _, b55⟩, ⟨_, _, _, _, b56⟩, ⟨_, _, _, _, b57⟩, ⟨_, _, _, _, b58⟩, ⟨_, _, _, _, b59⟩,
  ⟨_, _, _, _, b60⟩, ⟨_, _, _, _, b61⟩, ⟨_, _, _, _, b62⟩, ⟨_, _, _, _, b63⟩, ⟨_, _, _, _, b64⟩,
  ⟨_, _, _, _, b65⟩, ⟨_, _, _, _, b66⟩, ⟨_, _, _, _, b67⟩, ⟨_, _, _, _, b68⟩, ⟨_, _, _, _, b69⟩,
  ⟨_, _, _, _, b70⟩, ⟨_, _, _, _, b71⟩, ⟨_, _, _, _, b72⟩, ⟨_, _, _, _, b73⟩, ⟨_, _, _, _, b74⟩,
  ⟨_, _, _, _, b75⟩, ⟨_, _, _, _, b76⟩, ⟨_, _, _, _, b77⟩, ⟨_, _, _, _, b78⟩, ⟨_, _, _, _, b79⟩,
  ⟨_, _, _, _, b80⟩, ⟨_, _, _, _, b81⟩, ⟨_, _, _, _, b82⟩, ⟨_, _, _, _, b83⟩, ⟨_, _, _, _, b84⟩,
  ⟨_, _, _, _, b85⟩, ⟨_, _, _, _, b86⟩, ⟨_, _, _, _, b87⟩, ⟨_, _, _, _, b88⟩, ⟨_, _, _, _, b89⟩,
  ⟨_, _, _, _, b90⟩, ⟨_, _, _, _, b91⟩, ⟨_, _, _, _, b92⟩, ⟨_, _, _, _, b93⟩, ⟨_, _, _, _, b94⟩,
  ⟨_, _, _, _, b95⟩, ⟨_, _, _, _, b96⟩, ⟨_, _, _, _, b97⟩, ⟨_, _, _, _, b98⟩, ⟨_, _, _, _, b99⟩,
  ⟨_, _, _, _, b100⟩, ⟨_, _, _, _, b101⟩, ⟨_, _, _, _, b102⟩, ⟨_, _, _, _, b103⟩, ⟨_, _, _, _, b104⟩,
  ⟨_, _, _, _, b105⟩, ⟨_, _, _, _, b106⟩, ⟨_, _, _, _, b107⟩, ⟨_, _, _, _, b108⟩, ⟨_, _, _, _, b109⟩,
  ⟨_, _, _, _, b110⟩, ⟨_, _, _, _, b111⟩, ⟨_, _, _, _, b112⟩, ⟨_, _, _, _, b113⟩, ⟨_, _, _, _, b114⟩,
  ⟨_, _, _, _, b115⟩, ⟨_, _, _, _, b116⟩, ⟨_, _, _, _, b117⟩, ⟨_, _, _, _, b118⟩, ⟨_, _, _, _, b119⟩,
  ⟨_, _, _, _, b120⟩, ⟨_, _, _, _, b121⟩, ⟨_, _, _, _, b122⟩, ⟨_, _, _, _, b123⟩, ⟨_, _, _, _, b124⟩,
  ⟨_, _, _, _, b125⟩, ⟨_, _, _, _, b126⟩, ⟨_, _, _, _, b127⟩, ⟨_, _, _, _, b128⟩, ⟨_, _, _, _, b129⟩,
  ⟨_, _, _, _, b130⟩, ⟨_, _, _, _, b131⟩, ⟨_, _, _, _, b132⟩, ⟨_, _, _, _, b133⟩, ⟨_, _, _, _, b134⟩,
  ⟨_, _, _, _, b135⟩, ⟨_, _, _, _, b136⟩, ⟨_, _, _, _, b137⟩, ⟨_, _, _, _, b138⟩, ⟨_, _, _, _, b139⟩,
  ⟨_, _, _, _, b140⟩, ⟨_, _, _, _, b141⟩, ⟨_, _, _, _, b142⟩, ⟨_, _, _, _, b143⟩, ⟨_, _, _, _, b144⟩,
  ⟨_, _, _, _, b145⟩, ⟨_, _, _, _, b146⟩, ⟨_, _, _, _, b147⟩, ⟨_, _, _, _, b148⟩, ⟨_, _, _, _, b149⟩]

def l83 : List Nat := s83.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k0 : okS 13 b0.val = true ∧
    okS 13 b1.val = true ∧
    okS 13 b2.val = true ∧
    okS 13 b3.val = true ∧
    okS 13 b4.val = true ∧
    okS 13 b5.val = true ∧
    okS 13 b6.val = true ∧
    okS 13 b7.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k8 : okS 13 b8.val = true ∧
    okS 13 b9.val = true ∧
    okS 13 b10.val = true ∧
    okS 13 b11.val = true ∧
    okS 13 b12.val = true ∧
    okS 13 b13.val = true ∧
    okS 13 b14.val = true ∧
    okS 13 b15.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k16 : okS 13 b16.val = true ∧
    okS 13 b17.val = true ∧
    okS 13 b18.val = true ∧
    okS 13 b19.val = true ∧
    okS 13 b20.val = true ∧
    okS 13 b21.val = true ∧
    okS 13 b22.val = true ∧
    okS 13 b23.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k24 : okS 13 b24.val = true ∧
    okS 13 b25.val = true ∧
    okS 13 b26.val = true ∧
    okS 13 b27.val = true ∧
    okS 13 b28.val = true ∧
    okS 13 b29.val = true ∧
    okS 13 b30.val = true ∧
    okS 13 b31.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k32 : okS 13 b32.val = true ∧
    okS 13 b33.val = true ∧
    okS 13 b34.val = true ∧
    okS 13 b35.val = true ∧
    okS 13 b36.val = true ∧
    okS 13 b37.val = true ∧
    okS 13 b38.val = true ∧
    okS 13 b39.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k40 : okS 13 b40.val = true ∧
    okS 13 b41.val = true ∧
    okS 13 b42.val = true ∧
    okS 13 b43.val = true ∧
    okS 13 b44.val = true ∧
    okS 13 b45.val = true ∧
    okS 13 b46.val = true ∧
    okS 13 b47.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k48 : okS 13 b48.val = true ∧
    okS 13 b49.val = true ∧
    okS 13 b50.val = true ∧
    okS 13 b51.val = true ∧
    okS 13 b52.val = true ∧
    okS 13 b53.val = true ∧
    okS 13 b54.val = true ∧
    okS 13 b55.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k56 : okS 13 b56.val = true ∧
    okS 13 b57.val = true ∧
    okS 13 b58.val = true ∧
    okS 13 b59.val = true ∧
    okS 13 b60.val = true ∧
    okS 13 b61.val = true ∧
    okS 13 b62.val = true ∧
    okS 13 b63.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k64 : okS 13 b64.val = true ∧
    okS 13 b65.val = true ∧
    okS 13 b66.val = true ∧
    okS 13 b67.val = true ∧
    okS 13 b68.val = true ∧
    okS 13 b69.val = true ∧
    okS 13 b70.val = true ∧
    okS 13 b71.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k72 : okS 13 b72.val = true ∧
    okS 13 b73.val = true ∧
    okS 13 b74.val = true ∧
    okS 13 b75.val = true ∧
    okS 13 b76.val = true ∧
    okS 13 b77.val = true ∧
    okS 13 b78.val = true ∧
    okS 13 b79.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k80 : okS 13 b80.val = true ∧
    okS 13 b81.val = true ∧
    okS 13 b82.val = true ∧
    okS 13 b83.val = true ∧
    okS 13 b84.val = true ∧
    okS 13 b85.val = true ∧
    okS 13 b86.val = true ∧
    okS 13 b87.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k88 : okS 13 b88.val = true ∧
    okS 13 b89.val = true ∧
    okS 13 b90.val = true ∧
    okS 13 b91.val = true ∧
    okS 13 b92.val = true ∧
    okS 13 b93.val = true ∧
    okS 13 b94.val = true ∧
    okS 13 b95.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k96 : okS 13 b96.val = true ∧
    okS 13 b97.val = true ∧
    okS 13 b98.val = true ∧
    okS 13 b99.val = true ∧
    okS 13 b100.val = true ∧
    okS 13 b101.val = true ∧
    okS 12 b102.val = true ∧
    okS 12 b103.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k104 : okS 12 b104.val = true ∧
    okS 12 b105.val = true ∧
    okS 12 b106.val = true ∧
    okS 12 b107.val = true ∧
    okS 12 b108.val = true ∧
    okS 12 b109.val = true ∧
    okS 12 b110.val = true ∧
    okS 12 b111.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k112 : okS 12 b112.val = true ∧
    okS 12 b113.val = true ∧
    okS 12 b114.val = true ∧
    okS 12 b115.val = true ∧
    okS 12 b116.val = true ∧
    okS 12 b117.val = true ∧
    okS 12 b118.val = true ∧
    okS 12 b119.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k120 : okS 12 b120.val = true ∧
    okS 12 b121.val = true ∧
    okS 12 b122.val = true ∧
    okS 12 b123.val = true ∧
    okS 12 b124.val = true ∧
    okS 12 b125.val = true ∧
    okS 12 b126.val = true ∧
    okS 12 b127.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k128 : okS 12 b128.val = true ∧
    okS 12 b129.val = true ∧
    okS 12 b130.val = true ∧
    okS 12 b131.val = true ∧
    okS 12 b132.val = true ∧
    okS 12 b133.val = true ∧
    okS 12 b134.val = true ∧
    okS 12 b135.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k136 : okS 12 b136.val = true ∧
    okS 12 b137.val = true ∧
    okS 12 b138.val = true ∧
    okS 12 b139.val = true ∧
    okS 10 b140.val = true ∧
    okS 8 b141.val = true ∧
    okS 4 b142.val = true ∧
    okS 3 b143.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem k144 : okS 3 b144.val = true ∧
    okS 3 b145.val = true ∧
    okS 3 b146.val = true ∧
    okS 3 b147.val = true ∧
    okS 3 b148.val = true ∧
    okS 3 b149.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem ok83 : s83.all (fun x => okS x.1 x.2.2.2.2.val) = true :=
  Pilot.okc k0.1 (Pilot.okc k0.2.1 (Pilot.okc k0.2.2.1 (Pilot.okc k0.2.2.2.1 (Pilot.okc k0.2.2.2.2.1 (Pilot.okc k0.2.2.2.2.2.1 (Pilot.okc k0.2.2.2.2.2.2.1 (Pilot.okc k0.2.2.2.2.2.2.2 (Pilot.okc k8.1 (Pilot.okc k8.2.1 (Pilot.okc k8.2.2.1 (Pilot.okc k8.2.2.2.1 (Pilot.okc k8.2.2.2.2.1 (Pilot.okc k8.2.2.2.2.2.1 (Pilot.okc k8.2.2.2.2.2.2.1 (Pilot.okc k8.2.2.2.2.2.2.2 (Pilot.okc k16.1 (Pilot.okc k16.2.1 (Pilot.okc k16.2.2.1 (Pilot.okc k16.2.2.2.1 (Pilot.okc k16.2.2.2.2.1 (Pilot.okc k16.2.2.2.2.2.1 (Pilot.okc k16.2.2.2.2.2.2.1 (Pilot.okc k16.2.2.2.2.2.2.2 (Pilot.okc k24.1 (Pilot.okc k24.2.1 (Pilot.okc k24.2.2.1 (Pilot.okc k24.2.2.2.1 (Pilot.okc k24.2.2.2.2.1 (Pilot.okc k24.2.2.2.2.2.1 (Pilot.okc k24.2.2.2.2.2.2.1 (Pilot.okc k24.2.2.2.2.2.2.2 (Pilot.okc k32.1 (Pilot.okc k32.2.1 (Pilot.okc k32.2.2.1 (Pilot.okc k32.2.2.2.1 (Pilot.okc k32.2.2.2.2.1 (Pilot.okc k32.2.2.2.2.2.1 (Pilot.okc k32.2.2.2.2.2.2.1 (Pilot.okc k32.2.2.2.2.2.2.2 (Pilot.okc k40.1 (Pilot.okc k40.2.1 (Pilot.okc k40.2.2.1 (Pilot.okc k40.2.2.2.1 (Pilot.okc k40.2.2.2.2.1 (Pilot.okc k40.2.2.2.2.2.1 (Pilot.okc k40.2.2.2.2.2.2.1 (Pilot.okc k40.2.2.2.2.2.2.2 (Pilot.okc k48.1 (Pilot.okc k48.2.1 (Pilot.okc k48.2.2.1 (Pilot.okc k48.2.2.2.1 (Pilot.okc k48.2.2.2.2.1 (Pilot.okc k48.2.2.2.2.2.1 (Pilot.okc k48.2.2.2.2.2.2.1 (Pilot.okc k48.2.2.2.2.2.2.2 (Pilot.okc k56.1 (Pilot.okc k56.2.1 (Pilot.okc k56.2.2.1 (Pilot.okc k56.2.2.2.1 (Pilot.okc k56.2.2.2.2.1 (Pilot.okc k56.2.2.2.2.2.1 (Pilot.okc k56.2.2.2.2.2.2.1 (Pilot.okc k56.2.2.2.2.2.2.2 (Pilot.okc k64.1 (Pilot.okc k64.2.1 (Pilot.okc k64.2.2.1 (Pilot.okc k64.2.2.2.1 (Pilot.okc k64.2.2.2.2.1 (Pilot.okc k64.2.2.2.2.2.1 (Pilot.okc k64.2.2.2.2.2.2.1 (Pilot.okc k64.2.2.2.2.2.2.2 (Pilot.okc k72.1 (Pilot.okc k72.2.1 (Pilot.okc k72.2.2.1 (Pilot.okc k72.2.2.2.1 (Pilot.okc k72.2.2.2.2.1 (Pilot.okc k72.2.2.2.2.2.1 (Pilot.okc k72.2.2.2.2.2.2.1 (Pilot.okc k72.2.2.2.2.2.2.2 (Pilot.okc k80.1 (Pilot.okc k80.2.1 (Pilot.okc k80.2.2.1 (Pilot.okc k80.2.2.2.1 (Pilot.okc k80.2.2.2.2.1 (Pilot.okc k80.2.2.2.2.2.1 (Pilot.okc k80.2.2.2.2.2.2.1 (Pilot.okc k80.2.2.2.2.2.2.2 (Pilot.okc k88.1 (Pilot.okc k88.2.1 (Pilot.okc k88.2.2.1 (Pilot.okc k88.2.2.2.1 (Pilot.okc k88.2.2.2.2.1 (Pilot.okc k88.2.2.2.2.2.1 (Pilot.okc k88.2.2.2.2.2.2.1 (Pilot.okc k88.2.2.2.2.2.2.2 (Pilot.okc k96.1 (Pilot.okc k96.2.1 (Pilot.okc k96.2.2.1 (Pilot.okc k96.2.2.2.1 (Pilot.okc k96.2.2.2.2.1 (Pilot.okc k96.2.2.2.2.2.1 (Pilot.okc k96.2.2.2.2.2.2.1 (Pilot.okc k96.2.2.2.2.2.2.2 (Pilot.okc k104.1 (Pilot.okc k104.2.1 (Pilot.okc k104.2.2.1 (Pilot.okc k104.2.2.2.1 (Pilot.okc k104.2.2.2.2.1 (Pilot.okc k104.2.2.2.2.2.1 (Pilot.okc k104.2.2.2.2.2.2.1 (Pilot.okc k104.2.2.2.2.2.2.2 (Pilot.okc k112.1 (Pilot.okc k112.2.1 (Pilot.okc k112.2.2.1 (Pilot.okc k112.2.2.2.1 (Pilot.okc k112.2.2.2.2.1 (Pilot.okc k112.2.2.2.2.2.1 (Pilot.okc k112.2.2.2.2.2.2.1 (Pilot.okc k112.2.2.2.2.2.2.2 (Pilot.okc k120.1 (Pilot.okc k120.2.1 (Pilot.okc k120.2.2.1 (Pilot.okc k120.2.2.2.1 (Pilot.okc k120.2.2.2.2.1 (Pilot.okc k120.2.2.2.2.2.1 (Pilot.okc k120.2.2.2.2.2.2.1 (Pilot.okc k120.2.2.2.2.2.2.2 (Pilot.okc k128.1 (Pilot.okc k128.2.1 (Pilot.okc k128.2.2.1 (Pilot.okc k128.2.2.2.1 (Pilot.okc k128.2.2.2.2.1 (Pilot.okc k128.2.2.2.2.2.1 (Pilot.okc k128.2.2.2.2.2.2.1 (Pilot.okc k128.2.2.2.2.2.2.2 (Pilot.okc k136.1 (Pilot.okc k136.2.1 (Pilot.okc k136.2.2.1 (Pilot.okc k136.2.2.2.1 (Pilot.okc k136.2.2.2.2.1 (Pilot.okc k136.2.2.2.2.2.1 (Pilot.okc k136.2.2.2.2.2.2.1 (Pilot.okc k136.2.2.2.2.2.2.2 (Pilot.okc k144.1 (Pilot.okc k144.2.1 (Pilot.okc k144.2.2.1 (Pilot.okc k144.2.2.2.1 (Pilot.okc k144.2.2.2.2.1 (Pilot.okc k144.2.2.2.2.2 (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end

end Pilot.S83

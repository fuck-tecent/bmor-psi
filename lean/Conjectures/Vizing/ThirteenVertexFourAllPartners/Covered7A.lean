import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part0
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part2
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part3
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part4
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part5
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part6
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part7
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part8
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part9
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part10
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part11
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part12
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part13
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part14
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part15

namespace Vizing13

def seed_7_2 : PLift (SeedCov 7 3) := chk_472

def seed_7_5 : PLift (SeedCov 7 15) := chk_473

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_6 : PLift (SeedCov 7 19) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 19 [[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5],[1,0,3,2,5,4,6],[1,0,3,2,6,5,4],[1,0,3,2,5,6,4],[1,0,3,2,6,4,5]]).length ≤ 28 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_474.down chk_475.down)⟩

def seed_7_8 : PLift (SeedCov 7 33) := chk_476

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_15 : PLift (SeedCov 7 139) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 139 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]]).length ≤ 49 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_477.down (C0SliceCovered.join (by omega) (by omega) chk_478.down chk_479.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_16 : PLift (SeedCov 7 143) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 143 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]]).length ≤ 40 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_480.down chk_481.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_19 : PLift (SeedCov 7 275) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 275 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]).length ≤ 43 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_482.down (C0SliceCovered.join (by omega) (by omega) chk_483.down chk_484.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_20 : PLift (SeedCov 7 287) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 287 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]]).length ≤ 47 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_485.down chk_486.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_22 : PLift (SeedCov 7 395) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 395 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]]).length ≤ 48 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_487.down chk_488.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_24 : PLift (SeedCov 7 515) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 515 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]).length ≤ 39 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_489.down (C0SliceCovered.join (by omega) (by omega) chk_490.down chk_491.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_25 : PLift (SeedCov 7 519) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 519 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]]).length ≤ 25 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_492.down chk_493.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_26 : PLift (SeedCov 7 527) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 527 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]]).length ≤ 49 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_494.down (C0SliceCovered.join (by omega) (by omega) chk_495.down chk_496.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_28 : PLift (SeedCov 7 655) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 655 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]]).length ≤ 39 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_497.down chk_498.down)⟩

def seed_7_29 : PLift (SeedCov 7 787) := chk_499

def seed_7_35 : PLift (SeedCov 7 2127) := chk_500

def seed_7_38 : PLift (SeedCov 7 2187) := chk_501

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_40 : PLift (SeedCov 7 2443) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 2443 [[1,0,4,5,2,3,6]]).length ≤ 49 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_502.down chk_503.down)⟩

def seed_7_41 : PLift (SeedCov 7 2639) := chk_504

def seed_7_43 : PLift (SeedCov 7 4191) := chk_505

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_44 : PLift (SeedCov 7 4235) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 4235 [[0,2,1,3,5,4,6]]).length ≤ 56 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_506.down chk_507.down) (C0SliceCovered.join (by omega) (by omega) chk_508.down chk_509.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_48 : PLift (SeedCov 7 4751) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 4751 [[1,0,2,4,3,5,6]]).length ≤ 52 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_510.down chk_511.down)⟩

def seed_7_49 : PLift (SeedCov 7 6219) := chk_512

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_52 : PLift (SeedCov 7 6539) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 6539 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]]).length ≤ 45 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_513.down chk_514.down)⟩

def seed_7_55 : PLift (SeedCov 7 7051) := chk_515

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_56 : PLift (SeedCov 7 8271) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 8271 [[0,2,1,3,4,5,6]]).length ≤ 60 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_516.down chk_517.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_57 : PLift (SeedCov 7 8335) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 8335 []).length ≤ 89 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_518.down chk_519.down) (C0SliceCovered.join (by omega) (by omega) chk_520.down (C0SliceCovered.join (by omega) (by omega) chk_521.down chk_522.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_58 : PLift (SeedCov 7 8467) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 8467 [[1,0,3,2,5,4,6]]).length ≤ 53 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_523.down chk_524.down) (C0SliceCovered.join (by omega) (by omega) chk_525.down (C0SliceCovered.join (by omega) (by omega) chk_526.down chk_527.down)))⟩

def seed_7_59 : PLift (SeedCov 7 8479) := chk_528

def seed_7_60 : PLift (SeedCov 7 8543) := chk_529

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_61 : PLift (SeedCov 7 8587) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 8587 [[0,2,1,3,4,5,6]]).length ≤ 66 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_530.down chk_531.down) (C0SliceCovered.join (by omega) (by omega) chk_532.down chk_533.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_63 : PLift (SeedCov 7 8707) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 8707 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6]]).length ≤ 30 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_534.down chk_535.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_64 : PLift (SeedCov 7 8711) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 8711 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,3,5,4,6],[2,1,0,3,5,4,6],[1,2,0,3,5,4,6],[2,0,1,3,5,4,6]]).length ≤ 33 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_536.down chk_537.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_65 : PLift (SeedCov 7 8719) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 8719 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]]).length ≤ 46 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_538.down chk_539.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_66 : PLift (SeedCov 7 8847) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 8847 []).length ≤ 84 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_540.down chk_541.down) (C0SliceCovered.join (by omega) (by omega) chk_542.down (C0SliceCovered.join (by omega) (by omega) chk_543.down chk_544.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_67 : PLift (SeedCov 7 10319) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 10319 []).length ≤ 77 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_545.down chk_546.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_69 : PLift (SeedCov 7 10635) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 10635 [[0,1,3,2,5,4,6],[1,0,4,5,2,3,6],[1,0,5,4,3,2,6]]).length ≤ 31 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_547.down chk_548.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_74 : PLift (SeedCov 7 12943) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 12943 [[0,2,1,3,5,4,6]]).length ≤ 48 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_549.down chk_550.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_80 : PLift (SeedCov 7 16395) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 16395 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[0,1,3,2,5,4,6],[0,2,1,3,5,4,6],[0,3,2,1,5,4,6],[0,2,3,1,5,4,6],[0,3,1,2,5,4,6]]).length ≤ 32 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_551.down chk_552.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_81 : PLift (SeedCov 7 16399) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 16399 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]]).length ≤ 50 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_553.down (C0SliceCovered.join (by omega) (by omega) chk_554.down chk_555.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_82 : PLift (SeedCov 7 16403) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 16403 [[0,1,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]]).length ≤ 44 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_556.down (C0SliceCovered.join (by omega) (by omega) chk_557.down chk_558.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_83 : PLift (SeedCov 7 16415) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 16415 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]]).length ≤ 37 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_559.down chk_560.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_85 : PLift (SeedCov 7 16435) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 16435 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,5,4,6],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,5,4,6],[3,2,1,0,4,5,6],[1,0,3,2,5,4,6],[1,3,0,2,5,4,6],[2,0,3,1,5,4,6],[2,3,0,1,5,4,6],[3,2,1,0,5,4,6]]).length ≤ 25 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_561.down chk_562.down)⟩

def seed_7_87 : PLift (SeedCov 7 16479) := chk_563

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_89 : PLift (SeedCov 7 16523) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 16523 [[0,1,3,2,4,5,6]]).length ≤ 67 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_564.down chk_565.down) (C0SliceCovered.join (by omega) (by omega) chk_566.down chk_567.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_91 : PLift (SeedCov 7 16671) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 16671 [[1,0,2,3,4,5,6]]).length ≤ 65 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_568.down (C0SliceCovered.join (by omega) (by omega) chk_569.down chk_570.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_92 : PLift (SeedCov 7 16779) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 16779 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]]).length ≤ 40 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_571.down chk_572.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_93 : PLift (SeedCov 7 16911) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 16911 [[0,2,1,3,4,5,6]]).length ≤ 67 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_573.down chk_574.down) (C0SliceCovered.join (by omega) (by omega) chk_575.down chk_576.down))⟩

def seed_7_94 : PLift (SeedCov 7 17183) := chk_577

def seed_7_99 : PLift (SeedCov 7 20575) := chk_578

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_100 : PLift (SeedCov 7 20619) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 20619 [[0,2,1,3,5,4,6]]).length ≤ 55 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_579.down (C0SliceCovered.join (by omega) (by omega) chk_580.down chk_581.down))⟩

def seed_7_102 : PLift (SeedCov 7 24655) := chk_582

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_103 : PLift (SeedCov 7 24719) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 24719 [[1,0,2,4,3,5,6]]).length ≤ 54 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_583.down (C0SliceCovered.join (by omega) (by omega) chk_584.down chk_585.down))⟩

def seed_7_104 : PLift (SeedCov 7 24851) := chk_586

def seed_7_105 : PLift (SeedCov 7 24863) := chk_587

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_107 : PLift (SeedCov 7 24971) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 24971 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]]).length ≤ 39 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_588.down chk_589.down)⟩

def seed_7_109 : PLift (SeedCov 7 25095) := chk_590

def seed_7_110 : PLift (SeedCov 7 25103) := chk_591

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_111 : PLift (SeedCov 7 25231) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 25231 [[1,0,2,4,3,5,6],[3,4,5,0,1,2,6],[4,3,5,1,0,2,6]]).length ≤ 31 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_592.down chk_593.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_126 : PLift (SeedCov 7 133259) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 133259 [[0,1,2,3,5,4,6]]).length ≤ 63 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_594.down (C0SliceCovered.join (by omega) (by omega) chk_595.down chk_596.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_127_sl0 : PLift (C0SliceCovered 7 133515 [[0,2,1,3,4,6,5]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 133515 [[0,2,1,3,4,6,5]] 0 104 50 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_597.down (C1SliceCovered.join (by omega) (by omega) chk_598.down chk_599.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_127 : PLift (SeedCov 7 133515) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 133515 [[0,2,1,3,4,6,5]]).length ≤ 51 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_7_127_sl0.down (C0SliceCovered.join (by omega) (by omega) chk_600.down chk_601.down))⟩

def seed_7_129 : PLift (SeedCov 7 141391) := chk_602

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_131 : PLift (SeedCov 7 264271) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 264271 []).length ≤ 78 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_603.down chk_604.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_133_sl0 : PLift (C0SliceCovered 7 264587 [] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 264587 [] 0 104 85 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_605.down chk_606.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_133 : PLift (SeedCov 7 264587) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 264587 []).length ≤ 86 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_7_133_sl0.down (C0SliceCovered.join (by omega) (by omega) chk_607.down chk_608.down)) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_609.down chk_610.down) (C0SliceCovered.join (by omega) (by omega) chk_611.down chk_612.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_135 : PLift (SeedCov 7 266379) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 266379 [[0,1,3,2,4,6,5],[0,2,1,3,5,4,6],[0,3,2,1,6,5,4],[0,2,3,1,5,6,4],[0,3,1,2,6,4,5]]).length ≤ 26 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_613.down chk_614.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_136 : PLift (SeedCov 7 266383) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 266383 [[0,2,1,3,5,4,6]]).length ≤ 52 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_615.down chk_616.down)⟩

def seed_7_139 : PLift (SeedCov 7 268363) := chk_617

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_141_sl0 : PLift (C0SliceCovered 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 0 104 60 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_618.down chk_619.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_141 : PLift (SeedCov 7 268683) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]]).length ≤ 44 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_7_141_sl0.down (C0SliceCovered.join (by omega) (by omega) chk_620.down chk_621.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_142_sl1 : PLift (C0SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 282763 [[0,2,1,3,5,4,6]] 2 104 84 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_623.down chk_624.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_142_sl3 : PLift (C0SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 5 6) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 282763 [[0,2,1,3,5,4,6]] 5 100 78 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_626.down chk_627.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_142_sl5 : PLift (C0SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 7 8) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 282763 [[0,2,1,3,5,4,6]] 7 98 74 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_629.down chk_630.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_142 : PLift (SeedCov 7 282763) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 282763 [[0,2,1,3,5,4,6]]).length ≤ 54 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_622.down seed_7_142_sl1.down) (C0SliceCovered.join (by omega) (by omega) chk_625.down seed_7_142_sl3.down)) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_628.down seed_7_142_sl5.down) (C0SliceCovered.join (by omega) (by omega) chk_631.down (C0SliceCovered.join (by omega) (by omega) chk_632.down chk_633.down))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_144 : PLift (SeedCov 7 411743) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 411743 [[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]).length ≤ 29 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_634.down chk_635.down)⟩

def seed_7_145 : PLift (SeedCov 7 528479) := chk_636

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_146 : PLift (SeedCov 7 528523) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 528523 []).length ≤ 91 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_637.down (C0SliceCovered.join (by omega) (by omega) chk_638.down chk_639.down)) (C0SliceCovered.join (by omega) (by omega) chk_640.down (C0SliceCovered.join (by omega) (by omega) chk_641.down chk_642.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_147_sl0 : PLift (C0SliceCovered 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 0 104 35 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_643.down chk_644.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_147 : PLift (SeedCov 7 530827) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]]).length ≤ 36 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_7_147_sl0.down (C0SliceCovered.join (by omega) (by omega) chk_645.down chk_646.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_149 : PLift (SeedCov 7 532623) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 532623 [[1,0,2,4,3,6,5]]).length ≤ 49 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_647.down chk_648.down) (C0SliceCovered.join (by omega) (by omega) chk_649.down chk_650.down))⟩

end Vizing13

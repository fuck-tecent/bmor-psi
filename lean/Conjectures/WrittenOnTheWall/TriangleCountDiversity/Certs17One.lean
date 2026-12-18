import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs17One.Batch002

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def certs17One : List (JSpec × JCert) := certs17One_0 ++ certs17One_1 ++ certs17One_2 ++ certs17One_3 ++ certs17One_4 ++ certs17One_5 ++ certs17One_6 ++ certs17One_7 ++ certs17One_8 ++ certs17One_9 ++ certs17One_10 ++ certs17One_11 ++ certs17One_12 ++ certs17One_13 ++ certs17One_14 ++ certs17One_15 ++ certs17One_16 ++ certs17One_17 ++ certs17One_18 ++ certs17One_19 ++ certs17One_20 ++ certs17One_21 ++ certs17One_22 ++ certs17One_23 ++ certs17One_24 ++ certs17One_25 ++ certs17One_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certs17One_ok : ∀ p ∈ certs17One, checkJointEar p.1 p.2 = true := by
  intro p hp
  unfold certs17One at hp
  simp only [List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact List.all_eq_true.mp certs17One_0_ok p hp
  · exact List.all_eq_true.mp certs17One_1_ok p hp
  · exact List.all_eq_true.mp certs17One_2_ok p hp
  · exact List.all_eq_true.mp certs17One_3_ok p hp
  · exact List.all_eq_true.mp certs17One_4_ok p hp
  · exact List.all_eq_true.mp certs17One_5_ok p hp
  · exact List.all_eq_true.mp certs17One_6_ok p hp
  · exact List.all_eq_true.mp certs17One_7_ok p hp
  · exact List.all_eq_true.mp certs17One_8_ok p hp
  · exact List.all_eq_true.mp certs17One_9_ok p hp
  · exact List.all_eq_true.mp certs17One_10_ok p hp
  · exact List.all_eq_true.mp certs17One_11_ok p hp
  · exact List.all_eq_true.mp certs17One_12_ok p hp
  · exact List.all_eq_true.mp certs17One_13_ok p hp
  · exact List.all_eq_true.mp certs17One_14_ok p hp
  · exact List.all_eq_true.mp certs17One_15_ok p hp
  · exact List.all_eq_true.mp certs17One_16_ok p hp
  · exact List.all_eq_true.mp certs17One_17_ok p hp
  · exact List.all_eq_true.mp certs17One_18_ok p hp
  · exact List.all_eq_true.mp certs17One_19_ok p hp
  · exact List.all_eq_true.mp certs17One_20_ok p hp
  · exact List.all_eq_true.mp certs17One_21_ok p hp
  · exact List.all_eq_true.mp certs17One_22_ok p hp
  · exact List.all_eq_true.mp certs17One_23_ok p hp
  · exact List.all_eq_true.mp certs17One_24_ok p hp
  · exact List.all_eq_true.mp certs17One_25_ok p hp
  · exact List.all_eq_true.mp certs17One_26_ok p hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certs17One_cover : coveredOne 17 (certs17One.map Prod.fst) = true := by decide +kernel

end WrittenOnTheWallII.GraphConjecture384b.JointEar

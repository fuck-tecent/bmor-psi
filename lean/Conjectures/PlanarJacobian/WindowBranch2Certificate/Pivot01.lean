import Mathlib.Algebra.Ring.Defs

namespace WindowScalar

variable {K : Type*} [Ring K]

theorem pivot3row2 (p1_1 q2_2 : K)
    (row : -((1 : K) * p1_1) + ((2 : K) * q2_2) = 0) :
    (1 : K) * p1_1 = ((2 : K) * q2_2) := by
  exact add_left_cancel ((neg_add_cancel _).trans row.symm)

theorem pivot3row3 (p1_2 q2_3 : K)
    (row : -((4 : K) * p1_2) + ((4 : K) * q2_3) = 0) :
    (4 : K) * p1_2 = ((4 : K) * q2_3) := by
  exact add_left_cancel ((neg_add_cancel _).trans row.symm)

theorem pivot3row4 (p1_1 p1_2 p1_3 p2_2 p2_3 q2_2 q2_3 q2_4 q3_3 q3_4 : K)
    (row : -((7 : K) * p1_3) + ((1 : K) * p1_1 * q3_4 + (-3 : K) * p1_2 * q3_3 + (6 : K) * q2_4 + (2 : K) * p2_2 * q2_3 + (-2 : K) * p2_3 * q2_2) = 0) :
    (7 : K) * p1_3 = ((1 : K) * p1_1 * q3_4 + (-3 : K) * p1_2 * q3_3 + (6 : K) * q2_4 + (2 : K) * p2_2 * q2_3 + (-2 : K) * p2_3 * q2_2) := by
  exact add_left_cancel ((neg_add_cancel _).trans row.symm)

theorem pivot3row5 (p1_1 p1_2 p1_3 p1_4 p2_2 p2_4 q2_2 q2_4 q2_5 q3_3 q3_4 q3_5 : K)
    (row : -((10 : K) * p1_4) + ((2 : K) * p1_1 * q3_5 + (-2 : K) * p1_2 * q3_4 + (-6 : K) * p1_3 * q3_3 + (8 : K) * q2_5 + (4 : K) * p2_2 * q2_4 + (-4 : K) * p2_4 * q2_2) = 0) :
    (10 : K) * p1_4 = ((2 : K) * p1_1 * q3_5 + (-2 : K) * p1_2 * q3_4 + (-6 : K) * p1_3 * q3_3 + (8 : K) * q2_5 + (4 : K) * p2_2 * q2_4 + (-4 : K) * p2_4 * q2_2) := by
  exact add_left_cancel ((neg_add_cancel _).trans row.symm)

theorem pivot3row6 (p1_1 p1_2 p1_3 p1_4 p1_5 p2_2 p2_3 p2_4 p2_5 q2_2 q2_3 q2_4 q2_5 q2_6 q3_3 q3_4 q3_5 q3_6 : K)
    (row : -((13 : K) * p1_5) + ((3 : K) * p1_1 * q3_6 + (-1 : K) * p1_2 * q3_5 + (-5 : K) * p1_3 * q3_4 + (-9 : K) * p1_4 * q3_3 + (10 : K) * q2_6 + (6 : K) * p2_2 * q2_5 + (2 : K) * p2_3 * q2_4 + (-2 : K) * p2_4 * q2_3 + (-6 : K) * p2_5 * q2_2) = 0) :
    (13 : K) * p1_5 = ((3 : K) * p1_1 * q3_6 + (-1 : K) * p1_2 * q3_5 + (-5 : K) * p1_3 * q3_4 + (-9 : K) * p1_4 * q3_3 + (10 : K) * q2_6 + (6 : K) * p2_2 * q2_5 + (2 : K) * p2_3 * q2_4 + (-2 : K) * p2_4 * q2_3 + (-6 : K) * p2_5 * q2_2) := by
  exact add_left_cancel ((neg_add_cancel _).trans row.symm)

end WindowScalar

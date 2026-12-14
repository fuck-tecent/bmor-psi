import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Ternary125Even
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Escalator123

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Upstream revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Ported to the Goldbach toolchain. -/

/-! Universal quaternary Gram matrices used as sublattices in the discriminant-seven branch. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

theorem n1Target_D112c14 :
    IsUniversal !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,14] :=
  isUniversal_diag112c 14 Ternary.univ_11214

theorem n1Target_XA122k4 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,4] := by
  simpa using isUniversal_crossA122 4 (by norm_num) (by norm_num)

theorem n1Target_D124c14 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,14] :=
  isUniversal_124_00 14 univ_124_00_14

theorem n1Target_D111c3 :
    IsUniversal !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,3] :=
  isUniversal_diag111c 3 Ternary.univ_1113

theorem n1Target_P02k6 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,6] :=
  isUniversal_124_02 6 univ_124_02_6

theorem n1Target_CN3k4 :
    IsUniversal !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,4] :=
  isUniversal_CN3 4 univ_CN3_4

theorem n1Target_D112c10 :
    IsUniversal !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,10] :=
  isUniversal_diag112c 10 Ternary.univ_11210

theorem n1Target_CN2k3 :
    IsUniversal !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,3] :=
  isUniversal_CN2 3 univ_CN2_3

theorem n1Target_P02k14 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,14] :=
  isUniversal_124_02 14 univ_124_02_14

theorem n1Target_D122c6 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,6] :=
  isUniversal_diag122c 6 Ternary.univ_1226

theorem n1Target_D124c10 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,10] :=
  isUniversal_124_00 10 univ_124_00_10

theorem n1Target_CN4k4 :
    IsUniversal !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,4] :=
  isUniversal_CN4 4 univ_CN4_4

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

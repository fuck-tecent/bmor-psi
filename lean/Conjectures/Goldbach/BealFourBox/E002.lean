import Mathlib
import Conjectures.Goldbach.BealFourBox.E000
import Conjectures.Goldbach.BealFourBox.E001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

namespace OAI.NumberTheory.Beal.Tactic.PackedRing
private def er002t9 : Expr 4 := .add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))
private def er002t10 : Expr 4 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) er002t9
private def er002t19 : Expr 4 := .add (.pow (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) 2) (.pow (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) 2)
private def er002t27 : Expr 2 := .sub (.pow (.var 0) 2) (.pow (.var 1) 2)
private def er002t29 : Expr 2 := .mul (.mul (.var 0) (.var 1)) (.add er002t27 (.mul (.var 0) (.var 1)))
private def er002t34 : Expr 2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))
private def er002t37 : Expr 2 := .add (.mul (.num 19) er002t29) (.mul (.num 3) (.pow er002t34 2))
private def er002t40 : Expr 2 := .mul (.num 12) (.sub er002t37 (.num 0))
private def er002t47 : Expr 2 := .pow (.mul (.var 0) (.var 1)) 2
private def er002t49 : Expr 2 := .add (.pow (.add (.mul (.num 6) er002t27) (.mul (.num 19) (.mul (.var 0) (.var 1)))) 2) (.mul (.num 11) er002t47)
private def er002t54 : Expr 2 := .sub (.mul (.num 9) (.pow er002t34 2)) (.mul (.num 22) er002t29)
private def er002t56 : Expr 2 := .mul (.num 9) (.sub er002t54 (.num 0))
private def er002t63 : Expr 2 := .add (.pow (.sub (.mul (.num 9) er002t27) (.mul (.num 11) (.mul (.var 0) (.var 1)))) 2) (.mul (.num 5) er002t47)
private def er002t77 : Expr 2 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow (.var 0) 11) (.var 1)) (.mul (.mul (.num 11) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.var 0) (.pow (.var 1) 11)))
private def er002t80 : Expr 2 := .mul (.num 320) (.pow er002t34 6)
private def er002t83 : Expr 2 := .mul (.num 237) (.sub er002t77 (.neg er002t80))
private def er002t94 : Expr 2 := .mul (.mul (.num 64) (.add (.mul (.num 137) er002t37) (.mul (.num 86) er002t54))) (.pow (.sub (.pow er002t34 2) (.mul (.num 3) er002t29)) 2)
private def er002t97 : Expr 2 := .mul (.num 13312053) (.sub er002t80 er002t77)
private def er002t114 : Expr 2 := .add (.add (.add (.mul (.num 103055) (.pow er002t37 3)) (.mul (.mul (.num 312090) (.pow er002t37 2)) er002t54)) (.mul (.mul (.num 154932) er002t37) (.pow er002t54 2))) (.mul (.num 1166) (.pow er002t54 3))
private def er002t115 : Expr 2 := .mul (.num 64) er002t114
private def er002t136 : Expr 2 := .add (.add (.sub (.pow (.var 0) 20) (.mul (.mul (.num 228) (.pow (.var 0) 15)) (.pow (.var 1) 5))) (.mul (.mul (.num 494) (.pow (.var 0) 10)) (.pow (.var 1) 10))) (.mul (.mul (.num 228) (.pow (.var 0) 5)) (.pow (.var 1) 15))
private def er002t139 : Expr 2 := .mul (.neg (.num 20736)) (.add er002t136 (.pow (.var 1) 20))
private def er002t141 : Expr 2 := .mul (.num 20736) (.pow er002t34 10)
private def er002t144 : Expr 2 := .mul (.num 493039) (.sub er002t139 (.neg er002t141))
private def er002t158 : Expr 2 := .add (.add (.add (.mul (.num 108622) (.pow er002t37 3)) (.mul (.mul (.num 182493) (.pow er002t37 2)) er002t54)) (.mul (.mul (.num 174984) er002t37) (.pow er002t54 2))) (.mul (.num 99979) (.pow er002t54 3))
private def er002t161 : Expr 2 := .mul (.mul (.num 768) er002t158) (.pow er002t29 2)
private def er002t164 : Expr 2 := .mul (.num 9231169197) (.sub er002t141 er002t139)
private def er002t177 : Expr 2 := .add (.add (.mul (.num 1508882) (.pow er002t37 5)) (.mul (.mul (.num 35592295) (.pow er002t37 4)) er002t54)) (.mul (.mul (.num 71581880) (.pow er002t37 3)) (.pow er002t54 2))
private def er002t190 : Expr 2 := .add (.add (.add er002t177 (.mul (.mul (.num 66103520) (.pow er002t37 2)) (.pow er002t54 3))) (.mul (.mul (.num 32494630) er002t37) (.pow er002t54 4))) (.mul (.num 4052387) (.pow er002t54 5))
private def er002t191 : Expr 2 := .mul (.num 256) er002t190
private def er002t196 : Expr 2 := .mul (.num 12167) (.sub (.neg er002t77) (.mul (.num 256) (.pow er002t34 6)))
private def er002t199 : Expr 2 := .sub (.pow er002t34 2) (.mul (.num 5) er002t29)
private def er002t211 : Expr 2 := .add (.add (.mul (.num 7223) (.pow (.neg er002t199) 3)) (.mul (.mul (.num 9300) (.pow (.neg er002t199) 2)) er002t54)) (.mul (.mul (.num 1662) (.neg er002t199)) (.pow er002t54 2))
private def er002t215 : Expr 2 := .mul (.num 64) (.add er002t211 (.mul (.num 13) (.pow er002t54 3)))
private def er002t221 : Expr 2 := .mul (.num 2839714) (.sub (.neg er002t139) (.mul (.num 10000) (.pow er002t34 10)))
private def er002t232 : Expr 2 := .add (.add (.mul (.num 784027) (.pow er002t37 5)) (.mul (.mul (.num 32874625) (.pow er002t37 4)) er002t199)) (.mul (.mul (.num 309774190) (.pow er002t37 3)) (.pow er002t199 2))
private def er002t246 : Expr 2 := .add (.add (.add er002t232 (.mul (.mul (.num 1308981410) (.pow er002t37 2)) (.pow er002t199 3))) (.mul (.mul (.num 2331254375) er002t37) (.pow er002t199 4))) (.mul (.num 495307373) (.pow er002t199 5))
private def er002t262 : Expr 2 := .sub (.add (.mul (.mul (.mul (.num 11) (.neg (.var 1))) (.pow (.var 0) 10)) (.var 1)) (.mul (.mul (.mul (.num 66) (.neg (.var 1))) (.pow (.var 0) 5)) (.pow (.var 1) 6))) (.mul (.neg (.var 1)) (.pow (.var 1) 11))
private def er002t272 : Expr 2 := .sub (.add (.add er002t262 (.mul (.var 0) (.pow (.var 0) 11))) (.mul (.mul (.mul (.num 66) (.var 0)) (.pow (.var 0) 6)) (.pow (.var 1) 5))) (.mul (.mul (.mul (.num 11) (.var 0)) (.var 0)) (.pow (.var 1) 10))
private def er002t276 : Expr 2 := .mul (.num 38950081) (.sub (.pow (.mul (.num 144) (.pow er002t34 6)) 2) (.pow (.mul (.neg (.num 144)) er002t272) 2))
private def er002t286 : Expr 2 := .add (.add (.mul (.num 1405684) (.pow er002t37 4)) (.mul (.mul (.num 7501264) (.pow er002t37 3)) er002t54)) (.mul (.mul (.num 27020895) (.pow er002t37 2)) (.pow er002t54 2))
private def er002t295 : Expr 2 := .mul (.mul (.num 256) (.add (.add er002t286 (.mul (.mul (.num 22737874) er002t37) (.pow er002t54 3))) (.mul (.num 5472625) (.pow er002t54 4)))) (.pow er002t29 2)
private def er002t309 : Expr 2 := .add (.mul (.mul (.mul (.num 10) (.pow (.neg (.var 1)) 2)) (.pow (.var 0) 9)) (.var 1)) (.mul (.mul (.mul (.num 30) (.pow (.neg (.var 1)) 2)) (.pow (.var 0) 4)) (.pow (.var 1) 6))
private def er002t312 : Expr 2 := .mul (.mul (.num 2) (.neg (.var 1))) (.var 0)
private def er002t322 : Expr 2 := .sub (.add (.add er002t309 (.mul er002t312 (.pow (.var 0) 10))) (.mul (.mul (.mul (.mul (.num 72) (.neg (.var 1))) (.var 0)) (.pow (.var 0) 5)) (.pow (.var 1) 5))) (.mul er002t312 (.pow (.var 1) 10))
private def er002t332 : Expr 2 := .sub (.add er002t322 (.mul (.mul (.mul (.num 30) (.pow (.var 0) 2)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.num 10) (.pow (.var 0) 2)) (.var 0)) (.pow (.var 1) 9))
private def er002t337 : Expr 2 := .mul (.num 6241) (.sub (.pow er002t77 2) (.pow (.mul (.num 6) (.mul (.neg (.num 144)) er002t332)) 2))
private def er002t349 : Expr 2 := .mul (.mul (.num 1658880) (.add (.add (.mul (.num 5) (.pow er002t37 2)) (.mul (.mul (.num 1840) er002t37) er002t54)) (.mul (.num 773) (.pow er002t54 2)))) (.pow er002t29 4)
private def er002t366 : Expr 4 := .sub (.add (.mul (.mul (.mul (.num 11) (.var 0)) (.pow (.var 2) 10)) (.var 3)) (.mul (.mul (.mul (.num 66) (.var 0)) (.pow (.var 2) 5)) (.pow (.var 3) 6))) (.mul (.var 0) (.pow (.var 3) 11))
private def er002t380 : Expr 4 := .sub (.add (.add er002t366 (.mul (.var 1) (.pow (.var 2) 11))) (.mul (.mul (.mul (.num 66) (.var 1)) (.pow (.var 2) 6)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.num 11) (.var 1)) (.var 2)) (.pow (.var 3) 10))
private def er002t381 : Expr 4 := .mul (.neg (.num 144)) er002t380
private def er002t382 : Expr 4 := .mul er002t9 er002t381
private def er002t385 : Expr 4 := .sub (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))
private def er002t395 : Expr 4 := .sub (.add (.mul (.mul (.mul (.num 11) (.neg (.var 3))) (.pow (.var 2) 10)) (.var 3)) (.mul (.mul (.mul (.num 66) (.neg (.var 3))) (.pow (.var 2) 5)) (.pow (.var 3) 6))) (.mul (.neg (.var 3)) (.pow (.var 3) 11))
private def er002t405 : Expr 4 := .sub (.add (.add er002t395 (.mul (.var 2) (.pow (.var 2) 11))) (.mul (.mul (.mul (.num 66) (.var 2)) (.pow (.var 2) 6)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.num 11) (.var 2)) (.var 2)) (.pow (.var 3) 10))
private def er002t410 : Expr 4 := .add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))
private def er002t419 : Expr 4 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow (.var 2) 11) (.var 3)) (.mul (.mul (.num 11) (.pow (.var 2) 6)) (.pow (.var 3) 6))) (.mul (.var 2) (.pow (.var 3) 11)))
private def er002t421 : Expr 4 := .add (.mul er002t385 (.mul (.neg (.num 144)) er002t405)) (.mul er002t410 er002t419)
private def er002t437 : Expr 4 := .mul (.mul (.num 2) (.var 0)) (.var 1)
private def er002t439 : Expr 4 := .add (.add (.mul (.mul (.mul (.num 10) (.pow (.var 0) 2)) (.pow (.var 2) 9)) (.var 3)) (.mul (.mul (.mul (.num 30) (.pow (.var 0) 2)) (.pow (.var 2) 4)) (.pow (.var 3) 6))) (.mul er002t437 (.pow (.var 2) 10))
private def er002t453 : Expr 4 := .add (.sub (.add er002t439 (.mul (.mul (.mul (.mul (.num 72) (.var 0)) (.var 1)) (.pow (.var 2) 5)) (.pow (.var 3) 5))) (.mul er002t437 (.pow (.var 3) 10))) (.mul (.mul (.mul (.num 30) (.pow (.var 1) 2)) (.pow (.var 2) 6)) (.pow (.var 3) 4))
private def er002t460 : Expr 4 := .mul (.pow er002t9 2) (.mul (.neg (.num 144)) (.sub er002t453 (.mul (.mul (.mul (.num 10) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 3) 9))))
private def er002t469 : Expr 4 := .add (.mul (.mul (.mul (.num 10) (.pow (.neg (.var 3)) 2)) (.pow (.var 2) 9)) (.var 3)) (.mul (.mul (.mul (.num 30) (.pow (.neg (.var 3)) 2)) (.pow (.var 2) 4)) (.pow (.var 3) 6))
private def er002t471 : Expr 4 := .mul (.mul (.num 2) (.neg (.var 3))) (.var 2)
private def er002t480 : Expr 4 := .sub (.add (.add er002t469 (.mul er002t471 (.pow (.var 2) 10))) (.mul (.mul (.mul (.mul (.num 72) (.neg (.var 3))) (.var 2)) (.pow (.var 2) 5)) (.pow (.var 3) 5))) (.mul er002t471 (.pow (.var 3) 10))
private def er002t489 : Expr 4 := .sub (.add er002t480 (.mul (.mul (.mul (.num 30) (.pow (.var 2) 2)) (.pow (.var 2) 6)) (.pow (.var 3) 4))) (.mul (.mul (.mul (.num 10) (.pow (.var 2) 2)) (.var 2)) (.pow (.var 3) 9))
private def er002t498 : Expr 4 := .sub (.add (.mul (.pow er002t385 2) (.mul (.neg (.num 144)) er002t489)) (.mul (.mul (.mul (.num 2) er002t410) er002t9) er002t381)) (.mul (.pow er002t410 2) er002t419)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc0 : (Expr.sub er002t10 er002t19).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc1 : (Expr.sub er002t40 er002t49).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc2 : (Expr.sub er002t56 er002t63).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc3 : (Expr.sub er002t83 er002t94).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc4 : (Expr.sub er002t97 er002t115).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc5 : (Expr.sub er002t144 er002t161).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc6 : (Expr.sub er002t164 er002t191).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc7 : (Expr.sub er002t196 er002t215).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc8 : (Expr.sub er002t221 er002t246).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc9 : (Expr.sub er002t276 er002t295).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc10 : (Expr.sub er002t337 er002t349).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc11 : (Expr.sub er002t382 er002t421).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem er002tc12 : (Expr.sub er002t460 er002t498).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
end OAI.NumberTheory.Beal.Tactic.PackedRing
open OAI.NumberTheory.Beal.Tactic.PackedRing
-- OAI.NumberTheory.Beal.Edwards.Bounds
section
section
namespace OAI.NumberTheory.Beal.Edwards
noncomputable section
def dot (P Q : Point) : ℝ := P.u * Q.u + P.v * Q.v
def N (P : Point) : ℝ := dot P P
def quarterTurn (P : Point) : Point := ⟨-P.v, P.u⟩
lemma N_nonneg (P : Point) : 0 ≤ N P := by
  simpa only [N, dot, sq] using add_nonneg (sq_nonneg P.u) (sq_nonneg P.v)
lemma gram (P Q : Point) :
    N P * N Q = det P Q ^ 2 + dot P Q ^ 2 := by
  unfold N dot det
  exact equal_of_test (varsOfList (R := ℝ) 4 [P.u,P.v,Q.u,Q.v]) er002t10 er002t19 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er002tc0
lemma det_sq_le (P Q : Point) : det P Q ^ 2 ≤ N P * N Q := by
  rw [gram]
  exact le_add_of_nonneg_right (sq_nonneg _)
structure Angular (P : Point) : Prop where
  z_le : |Z P| ≤ 320 * N P ^ 6
  y_le : |Y P| ≤ 20736 * N P ^ 10
  lower : 256 * N P ^ 6 ≤ -Z P ∨ 10000 * N P ^ 10 ≤ -Y P
  b_le : polarCoeff1 P (quarterTurn P) ^ 2 ≤ (144 * N P ^ 6)^2
  c_le : (6 * polarCoeff2 P (quarterTurn P)) ^ 2 ≤ Z P ^ 2
private lemma cert (k w : ℝ) {x y : ℝ} (hk : 0 < k) (hw : 0 ≤ w)
    (e : k * (y - x) = w) : x ≤ y :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right (e.symm ▸ hw) hk)
lemma angular (P : Point) : Angular P := by
  let e := P.u^2 - P.v^2
  let f := P.u * P.v
  let d := N P ^ 2
  let t := f * (e + f)
  let a := 19*t + 3*d
  let b := 9*d - 22*t
  let c := d - 5*t
  have ha : 0 ≤ a :=
    cert 12 ((6*e + 19*f)^2 + 11*f^2) (by positivity) (by positivity)
      (by dsimp only [a, t, d, e, f, N, dot]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t40 er002t49 (hintsOfList [none,some [1,1]]) er002tc1)
  have hb : 0 ≤ b :=
    cert 9 ((9*e - 11*f)^2 + 5*f^2) (by positivity) (by positivity)
      (by dsimp only [b, t, d, e, f, N, dot]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t56 er002t63 (hintsOfList [none,some [1,1]]) er002tc2)
  constructor
  · refine abs_le.mpr ⟨?_, ?_⟩
    · exact cert 237
        (64 * (137*a + 86*b) * (d-3*t)^2) (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Z]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t83 er002t94 (hintsOfList [none,some [1,1]]) er002tc3)
    · exact cert 13312053
        (64 * (103055*a^3 + 312090*a^2*b + 154932*a*b^2 + 1166*b^3))
        (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Z]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t97 er002t115 (hintsOfList [none,some [1,1]]) er002tc4)
  · refine abs_le.mpr ⟨?_, ?_⟩
    · exact cert 493039
        (768 * (108622*a^3 + 182493*a^2*b + 174984*a*b^2 + 99979*b^3) * t^2)
        (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Y]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t144 er002t161 (hintsOfList [none,some [1,1]]) er002tc5)
    · exact cert 9231169197
        (256 * (1508882*a^5 + 35592295*a^4*b + 71581880*a^3*b^2 +
          66103520*a^2*b^3 + 32494630*a*b^4 + 4052387*b^5))
        (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Y]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t164 er002t191 (hintsOfList [none,some [1,1]]) er002tc6)
  · rcases le_total c 0 with h | h
    · left
      let r := -c
      have hr : 0 ≤ r := neg_nonneg.mpr h
      exact cert 12167
        (64 * (7223*r^3 + 9300*r^2*b + 1662*r*b^2 + 13*b^3))
        (by positivity) (by positivity)
        (by dsimp only [r,c,b,t,d,e,f,N,dot,Z]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t196 er002t215 (hintsOfList [none,some [1,1]]) er002tc7)
    · right
      exact cert 2839714
        (784027*a^5 + 32874625*a^4*c + 309774190*a^3*c^2 +
          1308981410*a^2*c^3 + 2331254375*a*c^4 + 495307373*c^5)
        (by positivity) (by positivity)
        (by dsimp only [c,a,t,d,e,f,N,dot,Y]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t221 er002t246 (hintsOfList [none,some [1,1]]) er002tc8)
  · exact cert 38950081
      (256 * (1405684*a^4 + 7501264*a^3*b + 27020895*a^2*b^2 +
        22737874*a*b^3 + 5472625*b^4) * t^2)
      (by positivity) (by positivity)
      (by dsimp only [a,b,t,d,e,f,N,dot,polarCoeff1,quarterTurn]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t276 er002t295 (hintsOfList [none,some [1,1]]) er002tc9)
  · exact cert 6241
      (1658880 * (5*a^2 + 1840*a*b + 773*b^2) * t^4)
      (by positivity) (by positivity)
      (by dsimp only [a,b,t,d,e,f,N,dot,Z,polarCoeff2,quarterTurn]; exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er002t337 er002t349 (hintsOfList [none,some [1,1]]) er002tc10)
def size (P : Point) : ℝ := max (|Z P| ^ 5) (|Y P| ^ 3)
lemma size_low (P : Point) : 10^12 * N P ^ 30 ≤ size P := by
  have hn := N_nonneg P
  rcases (angular P).lower with h|h
  · calc
      _ ≤ (256 * N P ^ 6)^5 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ |Z P|^5 := pow_le_pow_left₀ (by positivity) (h.trans (neg_le_abs _)) _
      _ ≤ _ := le_max_left _ _
  · calc
      _ ≤ (10000 * N P ^ 10)^3 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ |Y P|^3 := pow_le_pow_left₀ (by positivity) (h.trans (neg_le_abs _)) _
      _ ≤ _ := le_max_right _ _
lemma size_high (P : Point) : size P ≤ 10^13 * N P ^ 30 := by
  have hn := N_nonneg P
  refine max_le ?_ ?_
  · apply (pow_le_pow_left₀ (abs_nonneg _) (angular P).z_le 5).trans
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · apply (pow_le_pow_left₀ (abs_nonneg _) (angular P).y_le 3).trans
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
lemma size_compare {P Q : Point} (h : 0.999 * N P ≤ N Q) :
    size P ≤ 16 * size Q := by
  have hn := N_nonneg P
  calc
    _ ≤ _ := size_high P
    _ ≤ 16 * (10^12 * (0.999 * N P)^30) := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 16 * (10^12 * N Q^30) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (size_low Q) (by norm_num)
lemma N_low {P : Point} (h : 1 ≤ size P) : 0.36 ≤ N P := by
  by_contra! h'
  apply (h.trans (size_high P)).not_gt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (N_nonneg P) h'.le 30) (by positivity)) (by norm_num)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma N_high {P : Point} (h : size P ≤ 2^270) : N P ≤ 204 := by
  by_contra! h'
  apply ((size_low P).trans h).not_gt
  exact lt_of_lt_of_le (by rw [show (2 : ℝ)^270 = ((2 : ℝ)^135)^2 from pow_mul 2 135 2]; norm_num) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) h'.le 30) (by positivity))
structure ShortPair (P Q : Point) : Prop where
  det_sq : det P Q ^ 2 = 1
  low : 0.36 ≤ N P
  ordered : 0.999 * N P ≤ N Q
  centered : |dot P Q| ≤ 0.5 * N P
namespace ShortPair
variable {P Q : Point} (h : ShortPair P Q)
include h
lemma pos : 0 < N P := lt_of_lt_of_le (by norm_num) h.low
lemma gram_le : N P * N Q ≤ 1 + (0.5 * N P)^2 := by
  rw [gram, h.det_sq, ← sq_abs (dot P Q)]
  gcongr
  exact h.centered
lemma high : N P ≤ 1.156 := by
  by_contra! hb
  linarith only [
    mul_le_mul_of_nonneg_left h.ordered (N_nonneg P),
    h.gram_le,
    pow_le_pow_left₀ (by norm_num) hb.le 2]
lemma high' : N Q ≤ 3.1 := by
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [
    mul_le_mul_of_nonneg_left h.high (N_nonneg P),
    h.low, h.gram_le]
lemma boundZ : |Z P| ≤ 768 := by
  apply (angular P).z_le.trans
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (N_nonneg P) h.high 6) (by positivity)).trans (by norm_num)
lemma boundY : |Y P| ≤ 90000 := by
  apply (angular P).y_le.trans
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (N_nonneg P) h.high 10) (by positivity)).trans (by norm_num)
lemma boundB : 2 * |polarCoeff1 P Q| ≤ 600 + |Z P| := by
  have idn :
      N P * polarCoeff1 P Q = det P Q * polarCoeff1 P (quarterTurn P) + dot P Q * Z P := by
    dsimp only [N, dot, polarCoeff1, det, quarterTurn, Z]; exact equal_of_test (varsOfList (R := ℝ) 4 [Q.u,Q.v,P.u,P.v]) er002t382 er002t421 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er002tc11
  have hN := N_nonneg P
  have hdet : |det P Q| = 1 := by
    rcases sq_eq_one_iff.mp h.det_sq with e | e <;> simp [e]
  have absB : |polarCoeff1 P (quarterTurn P)| ≤ 144 * N P ^ 6 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (angular P).b_le
  have step : N P * |polarCoeff1 P Q| ≤ 144 * N P ^ 6 + 0.5 * N P * |Z P| := by
    rw [← abs_of_nonneg hN, ← abs_mul, idn, abs_of_nonneg hN]
    apply (abs_add_le _ _).trans
    rw [abs_mul, hdet, one_mul, abs_mul]
    exact add_le_add absB (mul_le_mul_of_nonneg_right h.centered (abs_nonneg _))
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [step,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN h.high 5) hN, hN]
lemma boundC : |polarCoeff2 P Q| ≤ |polarCoeff1 P Q| + 2 * |Z P| := by
  have idn : N P ^ 2 * polarCoeff2 P Q =
      det P Q ^ 2 * polarCoeff2 P (quarterTurn P) +
      2 * dot P Q * N P * polarCoeff1 P Q -
      dot P Q ^ 2 * Z P := by
    dsimp only [N, dot, polarCoeff1, polarCoeff2, det, quarterTurn, Z]; exact equal_of_test (varsOfList (R := ℝ) 4 [Q.u,Q.v,P.u,P.v]) er002t460 er002t498 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er002tc12
  have hN := N_nonneg P
  have hd := h.centered
  have absC : 6 * |polarCoeff2 P (quarterTurn P)| ≤ |Z P| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [mul_pow, sq_abs, sq_abs, ← mul_pow]
    exact (angular P).c_le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.pos)
  calc
    N P ^ 2 * |polarCoeff2 P Q|
        = |polarCoeff2 P (quarterTurn P) + 2 * dot P Q * N P * polarCoeff1 P Q - dot P Q^2 * Z P| := by
          rw [h.det_sq, one_mul] at idn
          rw [← idn, abs_mul, abs_of_nonneg (sq_nonneg (N P))]
    _ ≤ |polarCoeff2 P (quarterTurn P)| + |2 * dot P Q * N P * polarCoeff1 P Q| +
          |dot P Q^2 * Z P| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |polarCoeff2 P (quarterTurn P)| + 2 * (0.5 * N P) * N P * |polarCoeff1 P Q| +
          (0.5 * N P)^2 * |Z P| := by
        simp only [abs_mul, abs_pow, abs_of_nonneg hN, show |(2:ℝ)| = 2 by norm_num]
        gcongr
    _ ≤ N P ^ 2 * (|polarCoeff1 P Q| + 2 * |Z P|) := by
      linarith only [absC, abs_nonneg (Z P),
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.low 2)
          (abs_nonneg (Z P))]
lemma size_plus : size Q ≤ 16 * size (add P Q) := by
  have e : N (add P Q) = N P + N Q + 2 * dot P Q := by
    dsimp only [N, dot, add]; ring
  apply size_compare
  linarith only [e, (abs_le.mp h.centered).1, N_nonneg Q]
lemma size_minus : size Q ≤ 16 * size (add (dil (-1) P) Q) := by
  have e : N (add (dil (-1) P) Q) = N P + N Q - 2 * dot P Q := by
    dsimp only [N, dot, add, dil]; ring
  apply size_compare
  linarith only [e, (abs_le.mp h.centered).2, N_nonneg Q]
lemma box {m n : ℝ} (hs : size (add (dil m P) (dil n Q)) ≤ 2^270) :
    |m| < 26 ∧ |n| < 16 := by
  let R := add (dil m P) (dil n Q)
  have hR : N R ≤ 204 := N_high hs
  have hm : det R Q = m * det P Q := by
    dsimp only [R, add, dil, det]; ring
  have hn : det P R = n * det P Q := by
    dsimp only [R, add, dil, det]; ring
  have hm' := (det_sq_le R Q).trans
    (mul_le_mul hR h.high' (N_nonneg Q) (by positivity))
  have hn' := (det_sq_le P R).trans
    (mul_le_mul h.high hR (N_nonneg R) (by positivity))
  rw [hm, mul_pow, h.det_sq, mul_one] at hm'
  rw [hn, mul_pow, h.det_sq, mul_one] at hn'
  exact ⟨abs_lt.mpr (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hm' (by norm_num)) (by positivity)),
    abs_lt.mpr (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hn' (by norm_num)) (by positivity))⟩
end ShortPair
end
end OAI.NumberTheory.Beal.Edwards
end
end

-- OAI.NumberTheory.Beal.Edwards.Lift
section
namespace OAI.NumberTheory.Beal.Edwards
private lemma segment (b t z : ℝ) (hb : |b| ≤ 0.6) (h : 0 < -b / z)
    (ht : t ∈ Set.Ioo 0 1) : 0 < Z ⟨1,b*t⟩ / z := by
  have ht0 := ht.1
  have hv : |b*t| ≤ 0.6 := by
    rw [abs_mul, abs_of_pos ht0]
    exact (mul_le_of_le_one_right (abs_nonneg b) ht.2.le).trans hb
  have aux (k : ℕ) : |(b*t)^k| ≤ 0.6^k := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hv _
  have pos : 0 < 1 + 11 * (b*t)^5 - (b*t)^10 := by
    linarith only [(abs_le.mp (aux 5)).1, (abs_le.mp (aux 10)).2]
  have e : Z ⟨1,b*t⟩ / z = 1728 * (-b / z * t) * (1 + 11 * (b*t)^5 - (b*t)^10) := by
    dsimp only [Z]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [e]
  exact mul_pos (mul_pos (by norm_num) (mul_pos h ht0)) pos
private lemma X_dil (a : ℝ) (P : Point) : X (dil a P) = a^30 * X P := by
  dsimp only [X, dil]
  ring
lemma lift_real {z y x : ℝ} (hz : z ≠ 0) (hx : 0 ≤ x)
    (eqn : z^5 + y^3 + x^2 = 0) :
    ∃ P : Point, Z P = z ∧ Y P = y ∧ X P = -x := by
  obtain ⟨b, bs, bz, endpt⟩ :
      ∃ b : ℝ, |b| ≤ 0.6 ∧ 0 < -b / z ∧ 0 < X ⟨1,b⟩ := by
    rcases hz.lt_or_gt with h | h
    · exact ⟨0.6, by norm_num, div_pos_of_neg_of_neg (by norm_num) h, by norm_num [X]⟩
    · exact ⟨-0.6, by norm_num, div_pos (by norm_num) h, by norm_num [X]⟩
  let p (t : ℝ) : Point := ⟨1,b*t⟩
  let r (t : ℝ) := (Z (p t) / z) ^ ((12:ℝ)⁻¹)
  let g (t : ℝ) := X (p t) + (r t)^30 * x
  have cont : Continuous g := by
    have cz : Continuous fun t => Z (p t) := by dsimp only [Z,p]; fun_prop
    have cx : Continuous fun t => X (p t) := by dsimp only [X,p]; fun_prop
    have cr : Continuous r := (cz.div_const z).rpow_const (fun _ => Or.inr (by norm_num))
    exact cx.add ((cr.pow 30).mul continuous_const)
  have h0 : g 0 < 0 := by norm_num [g,r,p,Z,X]
  have h1 : 0 < g 1 := add_pos_of_pos_of_nonneg (by simpa [p] using endpt)
    (mul_nonneg ((by decide : Even 30).pow_nonneg _) hx)
  obtain ⟨t, ht, gt⟩ := intermediate_value_Ioo zero_le_one cont.continuousOn
    (show 0 ∈ Set.Ioo (g 0) (g 1) from ⟨h0, h1⟩)
  have hp : 0 < Z (p t) / z := segment b t z bs bz ht
  have hr : r t ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  let P := dil ((r t)⁻¹) (p t)
  have hZ : Z P = z := by
    have e : r t ^ 12 = Z (p t) / z := Real.rpow_inv_natCast_pow hp.le (by decide)
    unfold P
    rw [Z_dil, inv_pow, ← (eq_div_iff hz).mp e,
      inv_mul_cancel_left₀ (pow_ne_zero _ hr)]
  have hX : X P = -x := by
    have e : X (p t) = r t ^ 30 * (-x) := by
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left gt
    unfold P
    rw [X_dil, inv_pow, e, inv_mul_cancel_left₀ (pow_ne_zero _ hr)]
  refine ⟨P, hZ, ?_, hX⟩
  apply (by decide : Odd 3).strictMono_pow.injective
  have syz := syzygy P
  rw [hZ,hX,neg_sq] at syz
  exact add_left_cancel (add_right_cancel (syz.trans eqn.symm))
end OAI.NumberTheory.Beal.Edwards
end

-- OAI.NumberTheory.Beal.Edwards.Descent
section
namespace OAI.NumberTheory.Beal.Edwards
noncomputable section
structure Good (P Q : Point) : Prop where
  det_sq : det P Q ^ 2 = 1
  integral : ∃ v : Form ℤ, v.map Int.cast = polar P Q
  hit : ∃ m n z y : ℤ, IsCoprime m n ∧ Bad z y ∧
    Z (add (dil m P) (dil n Q)) = z ∧ Y (add (dil m P) (dil n Q)) = y
lemma dil_one (P : Point) : dil 1 P = P := by
  apply Point.ext <;> exact one_mul _
lemma integral_of_scales {v : Form ℝ} {s t : ℤ} {v₁ v₂ : Form ℤ}
    (cp : IsCoprime s t) (hs : v₁.map Int.cast = v.scale s)
    (ht : v₂.map Int.cast = v.scale t) :
    ∃ w : Form ℤ, w.map Int.cast = v := by
  have claim (i : Slot) : ∃ z : ℤ, (z:ℝ) = v.get i := by
    have e₁ := congrArg (·.get i) hs
    have e₂ := congrArg (·.get i) ht
    simp only [Form.get_map, Form.get_scale] at e₁ e₂
    obtain ⟨a, b, e⟩ := (cp.pow : IsCoprime (s^i.deg) (t^i.deg))
    refine ⟨a * v₁.get i + b * v₂.get i, ?_⟩
    have ee := congrArg (Int.cast (R := ℝ)) e
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one] at ee
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, e₁, e₂,
      ← mul_assoc, ← mul_assoc, ← add_mul, ee, one_mul]
  refine ⟨Form.ofFn (fun i => (claim i).choose), Form.ext fun i => ?_⟩
  rw [Form.get_map, Form.get_ofFn]
  exact (claim i).choose_spec
lemma good_partner {P : Point} {a b z y x : ℤ} (bad : Bad z y)
    (hZ : Z P = z) (hY : Y P = y) (hX : X P = x)
    (bez : a*z + b*y = 1) :
    Good P (partner P a b) := by
  have bez' : (a:ℝ)*Z P + (b:ℝ)*Y P = 1 := by
    rw [hZ, hY]
    exact_mod_cast bez
  constructor
  · rw [det_partner, bez', one_pow]
  · refine integral_of_scales (v₁ := (chartZ x y z).shear (-b*x))
      (v₂ := (chartY x y z).shear (a*x)) ⟨a,b,bez⟩ ?_ ?_
    · rw [(intCast_preserves ℝ).shear, (intCast_preserves ℝ).map_chartZ,
        Int.cast_mul, Int.cast_neg, ← hX, ← hY, ← hZ,
        ← scale_polar, Z_partner, bez', dil_one, shear_polar, polar_WZ]
    · rw [(intCast_preserves ℝ).shear, (intCast_preserves ℝ).map_chartY,
        Int.cast_mul, ← hX, ← hY, ← hZ,
        ← scale_polar, Y_partner, bez', dil_one, shear_polar, polar_WY]
  · refine ⟨1,0,z,y, ⟨1,0, by simp⟩, bad, ?_⟩
    have e (Q : Point) : add (dil 1 P) (dil 0 Q) = P := by
      apply Point.ext <;> simp [add,dil]
    rw [Int.cast_one, Int.cast_zero, e]
    exact ⟨hZ, hY⟩
lemma exists_good {z y : ℤ} (h : Bad z y) : ∃ P Q, Good P Q := by
  obtain ⟨u, _, eqn⟩ := h.equation
  obtain ⟨a, b, bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h.primitive
  have eqn' : (z:ℝ)^5 + (y:ℝ)^3 + ((u:ℝ)^2)^2 = 0 := by
    rw [← pow_mul]; exact_mod_cast eqn
  obtain ⟨P, hZ, hY, hX⟩ := lift_real (by exact_mod_cast h.nonzeroZ) (sq_nonneg _) eqn'
  exact ⟨_,_, good_partner (x := -(u:ℤ)^2) h hZ hY
    (by simpa only [Int.cast_neg, Int.cast_pow, Int.cast_natCast] using hX) bez⟩
namespace Good
variable {P Q : Point}
lemma swap (h : Good P Q) : Good Q P := by
  constructor
  · rw [show det Q P = -det P Q by unfold det; ring, neg_sq, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.swap, by rw [Form.map_swap, e, ← swap_polar]⟩
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨n,m,z,y,cp.symm,bad,?_⟩
    rw [show add (dil n Q) (dil m P) = add (dil m P) (dil n Q) by
      apply Point.ext <;> exact add_comm _ _]
    exact hh
lemma det_flip : det P (dil (-1) Q) = -det P Q := by
  dsimp only [det,dil]; ring
lemma flip (h : Good P Q) : Good P (dil (-1) Q) := by
  constructor
  · rw [det_flip, neg_sq, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    refine ⟨v.scale (-1), ?_⟩
    rw [(intCast_preserves ℝ).scale, e, Int.cast_neg, Int.cast_one, scale_polar]
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨m,-n,z,y,cp.neg_right,bad,?_⟩
    rw [Int.cast_neg, show dil (-(n:ℝ)) (dil (-1) Q) = dil n Q by
      apply Point.ext <;> simp [dil]]
    exact hh
lemma det_shear (a : ℝ) : det P (add Q (dil a P)) = det P Q := by
  dsimp only [det,add,dil]; ring
lemma shear (h : Good P Q) (a : ℤ) : Good P (add Q (dil a P)) := by
  constructor
  · rw [det_shear, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.shear a, by rw [(intCast_preserves ℝ).shear, e, shear_polar]⟩
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨m-n*a,n,z,y, by simpa using cp, bad, ?_⟩
    have e : add (dil ((m:ℝ)-n*a) P) (dil n (add Q (dil a P))) =
        add (dil m P) (dil n Q) := by
      apply Point.ext <;> dsimp only [add,dil] <;> ring
    rw [Int.cast_sub, Int.cast_mul, e]
    exact hh
lemma pos (h : Good P Q) : 0 < N P := by
  have d := det_sq_le P Q
  rw [h.det_sq] at d
  exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one d) (N_nonneg Q)
lemma center (h : Good P Q) : ∃ Q', Good P Q' ∧
    0 ≤ det P Q' * X P ∧ |dot P Q'| ≤ 0.5 * N P := by
  obtain ⟨R, hr, hx⟩ : ∃ R, Good P R ∧ 0 ≤ det P R * X P := by
    rcases le_total 0 (det P Q * X P) with hx|hx
    · exact ⟨Q,h,hx⟩
    · refine ⟨_, h.flip, ?_⟩
      rwa [det_flip, neg_mul, neg_nonneg]
  let a := round (dot P R / N P)
  refine ⟨_, hr.shear (-a), by rwa [det_shear], ?_⟩
  have e : dot P (add R (dil (-(a:ℝ)) P)) = (dot P R / N P - a) * N P := by
    rw [sub_mul, div_mul_cancel₀ _ h.pos.ne']
    dsimp only [add,dil,N,dot]
    ring
  rw [Int.cast_neg, e, abs_mul, abs_of_pos h.pos]
  apply mul_le_mul_of_nonneg_right _ h.pos.le
  rw [show (0.5:ℝ) = 1/2 by norm_num]
  exact abs_sub_round _
lemma almost (hne : ∃ P Q, Good P Q) :
    ∃ P Q, Good P Q ∧ 0 ≤ det P Q * X P ∧
      |dot P Q| ≤ 0.5 * N P ∧ N P ≤ N Q + 0.0001 := by
  let S := {r | ∃ P Q, Good P Q ∧ r = N P}
  have ne : S.Nonempty := by
    obtain ⟨P,Q,h⟩ := hne
    exact ⟨_,P,Q,h,rfl⟩
  have bd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P,Q,_,rfl⟩
    exact N_nonneg P
  obtain ⟨_, ⟨P,R,h,rfl⟩, hlo⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right (sInf S) (by norm_num : (0:ℝ) < 0.0001))
  obtain ⟨Q,hq,hx,hd⟩ := h.center
  exact ⟨P,Q,hq,hx,hd, hlo.le.trans (add_le_add
    (csInf_le bd ⟨Q,P,hq.swap,rfl⟩) le_rfl)⟩
lemma hit_nonneg (h : Good P Q) :
    ∃ m n z y : ℤ, 0 ≤ n ∧ IsCoprime m n ∧ Bad z y ∧
    Z (add (dil m P) (dil n Q)) = z ∧ Y (add (dil m P) (dil n Q)) = y := by
  obtain ⟨m,n,z,y,cp,bad,hZ,hY⟩ := h.hit
  rcases le_total 0 n with hn | hn
  · exact ⟨m,n,z,y,hn,cp,bad,hZ,hY⟩
  · refine ⟨-m,-n,z,y,neg_nonneg.mpr hn,cp.neg_left.neg_right,bad,?_⟩
    have e : add (dil (-(m:ℝ)) P) (dil (-(n:ℝ)) Q) =
        dil (-1) (add (dil m P) (dil n Q)) := by
      apply Point.ext <;> dsimp only [add,dil] <;> ring
    rw [Int.cast_neg, Int.cast_neg, e, Z_dil, Y_dil, hZ, hY]
    norm_num
lemma cast_height {z y : ℤ} (hZ : Z P = z) (hY : Y P = y) :
    (height (z,y) : ℝ) = size P := by
  simp only [height, size, hZ, hY, Nat.cast_max, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs]
lemma last (h : Good P Q) (sh : ShortPair P Q)
    {v : Form ℤ} (hv : v.map Int.cast = polar P Q) :
    Last v := by
  have ev (m : ℤ) (n : ℕ) :
      Z (add (dil m P) (dil n Q)) = (v.eval m n).1 ∧
      Y (add (dil m P) (dil n Q)) = (v.eval m n).2 := by
    have e := (intCast_preserves ℝ).eval v m n
    rw [hv, eval_polar, h.det_sq, mul_one] at e
    exact Prod.mk.inj e.symm
  have cmp (m : ℤ) (n : ℕ) (r : ℤ) (s : ℕ)
      (hle : size (add (dil m P) (dil n Q)) ≤ 16 * size (add (dil r P) (dil s Q))) :
      height (v.eval m n) ≤ 16 * height (v.eval r s) := by
    have ch (a : ℤ) (b : ℕ) : (height (v.eval a b) : ℝ) =
        size (add (dil a P) (dil b Q)) :=
      cast_height (ev a b).1 (ev a b).2
    rw [← ch, ← ch] at hle
    exact_mod_cast hle
  have e1 (R : Point) : add R (dil 0 Q) = R := by apply Point.ext <;> simp [add,dil]
  have e2 (R : Point) : add (dil 0 P) R = R := by apply Point.ext <;> simp [add,dil]
  constructor
  · apply cmp
    rw [Int.cast_one, Nat.cast_zero, Int.cast_zero, Nat.cast_one, e1, e2, dil_one, dil_one]
    exact size_compare sh.ordered
  · apply cmp
    rw [Int.cast_zero, Nat.cast_one, Int.cast_one, e2, dil_one, dil_one]
    exact sh.size_plus
  · apply cmp
    rw [Int.cast_zero, Nat.cast_one, Int.cast_neg, Int.cast_one, e2, dil_one]
    exact sh.size_minus
  · obtain ⟨m,n,z,y,hn,cp,bad,hZ,hY⟩ := h.hit_nonneg
    obtain ⟨n,rfl⟩ : ∃ t : ℕ, n = t := ⟨n.toNat, by omega⟩
    rw [Int.cast_natCast] at hZ hY
    have hs : size (add (dil m P) (dil n Q)) ≤ 2^270 := by
      rw [← cast_height hZ hY]
      exact_mod_cast bad.height_le
    obtain ⟨bm,bn⟩ := sh.box hs
    have bm' : m.natAbs < 26 := by
      have : (m.natAbs : ℝ) < 26 := by rwa [Nat.cast_natAbs, Int.cast_abs]
      exact_mod_cast this
    have bn' : n < 16 := by exact_mod_cast (abs_lt.mp bn).2
    have ez : (v.eval m n).1 = z := Int.cast_injective ((ev m n).1.symm.trans hZ)
    have ey : (v.eval m n).2 = y := Int.cast_injective ((ev m n).2.symm.trans hY)
    exact ⟨m,n, by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp cp, by rwa [ez,ey]⟩
lemma integral_of_twice_and_square {r : ℝ} {s t : ℤ}
    (h2 : 2*r = s) (hsq : r^2 = t) : ∃ x : ℤ, r = x := by
  have e : s^2 = 4*t := by
    have : (s:ℝ)^2 = 4*(t:ℝ) := by rw [← h2, ← hsq]; ring
    exact_mod_cast this
  have ev : Even (s^2) := ⟨2*t, by rw [e]; ring⟩
  obtain ⟨x,hx⟩ := (Int.even_pow.mp ev).1
  exact ⟨x, by rw [hx, Int.cast_add] at h2; linarith only [h2]⟩
lemma form_inj {v w : Form ℤ}
    (h : v.map (Int.cast (R := ℝ)) = w.map Int.cast) : v = w := by
  refine Form.ext fun i => ?_
  have e := congrArg (·.get i) h
  simp only [Form.get_map] at e
  exact Int.cast_injective e
lemma obstruct (h : Good P Q) (hx : 0 ≤ det P Q * X P)
    (hd : |dot P Q| ≤ 0.5 * N P) (ho : N P ≤ N Q + 0.0001) :
    ∃ v x y z, Obstruction v x y z := by
  obtain ⟨v,hv⟩ := h.integral
  have hb : polarCoeff1 P Q = v.a1 := congrArg Form.a1 hv.symm
  have hc : polarCoeff2 P Q = v.a2 := congrArg Form.a2 hv.symm
  have hd' : polarCoeff3 P Q = v.a3 := congrArg Form.a3 hv.symm
  have he : polarCoeff4 P Q = v.a4 := congrArg Form.a4 hv.symm
  obtain ⟨z,hZ⟩ : ∃ z : ℤ, Z P = z := ⟨v.a0, congrArg Form.a0 hv.symm⟩
  have hess := hessian P Q
  rw [h.det_sq, mul_one, hZ, hc, hb] at hess
  obtain ⟨y,hY⟩ : ∃ y : ℤ, Y P = y := by
    exact ⟨z*v.a2 - v.a1^2, by rw [hess, Int.cast_sub, Int.cast_mul, Int.cast_pow]⟩
  rw [hY] at hess
  have syz : (z:ℝ)^5 + (y:ℝ)^3 + (det P Q * X P)^2 = 0 := by
    rw [← hZ, ← hY, mul_pow, h.det_sq, one_mul]
    exact syzygy P
  have jac := jacobian P Q
  rw [pow_succ (det P Q) 2, h.det_sq, one_mul, mul_one, hZ, hd', hb, hc, hY] at jac
  obtain ⟨x,hX⟩ : ∃ x : ℤ, det P Q * X P = x := by
    refine integral_of_twice_and_square
      (s := z*(z*v.a3 - v.a1*v.a2) - 2*v.a1*y) (t := -(z^5 + y^3)) ?_ ?_
    · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using jac
    · rw [Int.cast_neg, Int.cast_add, Int.cast_pow, Int.cast_pow]
      exact eq_neg_of_add_eq_zero_right syz
  rw [hX] at hx syz jac
  have sizePos : 0 < size P := by
    have pp := h.pos
    exact lt_of_lt_of_le (by positivity) (size_low P)
  have ht : 1 ≤ height (z,y) := by
    rw [← cast_height hZ hY] at sizePos
    exact Nat.succ_le_iff.mpr (by exact_mod_cast sizePos)
  have low : 0.36 ≤ N P := N_low (by rw [← cast_height hZ hY]; exact_mod_cast ht)
  have sh : ShortPair P Q := ⟨h.det_sq, low, by linarith only [low,ho], hd⟩
  refine ⟨v,x,y,z, ?_⟩
  constructor
  · by_contra! hz
    rw [hz.1,hz.2] at ht
    exact (by decide : ¬ 1 ≤ height (0,0)) ht
  · exact_mod_cast syz
  · exact_mod_cast hx
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat, ← hZ]
    exact sh.boundZ
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat, ← hY]
    exact sh.boundY
  · apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
      Nat.cast_ofNat, ← hb, ← hZ]
    exact sh.boundB
  · apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
      Nat.cast_ofNat, ← hc, ← hb, ← hZ]
    exact sh.boundC
  · exact_mod_cast hess
  · exact_mod_cast jac
  · have rel := transvectant P Q
    rw [hZ, he, hb, hd', hc] at rel
    exact_mod_cast rel
  · apply form_inj
    rw [(intCast_preserves ℝ).scale, (intCast_preserves ℝ).shear,
      (intCast_preserves ℝ).map_chartZ, hv, ← hX, ← hY, ← hZ, ← hb]
    exact recoverZ P Q h.det_sq
  · apply form_inj
    rw [(intCast_preserves ℝ).scale, (intCast_preserves ℝ).shear,
      (intCast_preserves ℝ).scale, (intCast_preserves ℝ).map_chartY, hv]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ← hX, ← hY, ← hZ, ← hd', ← hb, ← hc]
    exact recoverY P Q h.det_sq
  · exact h.last sh hv
end Good
end
theorem descent {z y : ℤ} (h : Bad z y) :
    ∃ v x y' z', Obstruction v x y' z' := by
  obtain ⟨_,_,hg,hx,hd,ho⟩ := Good.almost (exists_good h)
  exact hg.obstruct hx hd ho
end OAI.NumberTheory.Beal.Edwards
end

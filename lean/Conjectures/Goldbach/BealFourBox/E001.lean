import Conjectures.Goldbach.BealFourBox.U001
import Mathlib
import Conjectures.Goldbach.BealFourBox.E000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

open OAI.NumberTheory.Beal.Tactic.PackedRing
-- OAI.NumberTheory.Beal.Edwards.Klein
section
section
namespace OAI.NumberTheory.Beal.Edwards
noncomputable section
structure Point where
  u : ℝ
  v : ℝ
theorem Point.ext {P Q : Point} (hu : P.u = Q.u) (hv : P.v = Q.v) : P = Q := by cases P; cases Q; simp_all
def add (P Q : Point) : Point := ⟨P.u + Q.u, P.v + Q.v⟩
def dil (a : ℝ) (P : Point) : Point := ⟨a * P.u, a * P.v⟩
def det (P Q : Point) : ℝ := P.u * Q.v - P.v * Q.u
def Z (P : Point) : ℝ :=
  let u := P.u; let v := P.v;
  -1728 * (u^11 * v + 11*u^6*v^6 - u*v^11)
def Y (P : Point) : ℝ :=
  let u := P.u; let v := P.v;
  -20736 * (u^20 - 228*u^15*v^5 + 494*u^10*v^10 + 228*u^5*v^15 + v^20)
def X (P : Point) : ℝ :=
  let u := P.u; let v := P.v;
  2985984 * (-u^30 - 522*u^25*v^5 + 10005*u^20*v^10 + 10005*u^10*v^20 +
    522*u^5*v^25 - v^30)
def WZ (P : Point) : Point :=
  let u := P.u; let v := P.v;
  ⟨144 * (u^11 + 66*u^6*v^5 - 11*u*v^10),
   -144 * (11*u^10*v + 66*u^5*v^6 - v^11)⟩
def WY (P : Point) : Point :=
  let u := P.u; let v := P.v;
  ⟨20736*v^4 * (-57*u^15 + 247*u^10*v^5 + 171*u^5*v^10 + v^15),
   20736*u^4 * (-u^15 + 171*u^10*v^5 - 247*u^5*v^10 - 57*v^15)⟩
def polarCoeff1 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (11 * a * u^10 * v + 66 * a * u^5 * v^6 - a * v^11 + b * u^11 + 66 * b * u^6 * v^5 - 11 *
    b * u * v^10)
def polarCoeff2 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (10 * a^2 * u^9 * v + 30 * a^2 * u^4 * v^6 + 2 * a * b * u^10 + 72 * a * b * u^5 * v^5 -
    2 * a * b * v^10 + 30 * b^2 * u^6 * v^4 - 10 * b^2 * u * v^9)
def polarCoeff3 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (9 * a^3 * u^8 * v + 12 * a^3 * u^3 * v^6 + 3 * a^2 * b * u^9 + 54 * a^2 * b * u^4 * v^5
    + 54 * a * b^2 * u^5 * v^4 - 3 * a * b^2 * v^9 + 12 * b^3 * u^6 * v^3 - 9 * b^3 * u * v^8)
def polarCoeff4 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (8 * a^4 * u^7 * v + 4 * a^4 * u^2 * v^6 + 4 * a^3 * b * u^8 + 32 * a^3 * b * u^3 * v^5 +
    60 * a^2 * b^2 * u^4 * v^4 + 32 * a * b^3 * u^5 * v^3 - 4 * a * b^3 * v^8 + 4 * b^4 * u^6 *
    v^2 - 8 * b^4 * u * v^7)
def polarCoeff5 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (7 * a^5 * u^6 * v + a^5 * u * v^6 + 5 * a^4 * b * u^7 + 15 * a^4 * b * u^2 * v^5 + 50 *
    a^3 * b^2 * u^3 * v^4 + 50 * a^2 * b^3 * u^4 * v^3 + 15 * a * b^4 * u^5 * v^2 - 5 * a * b^4 *
    v^7 + b^5 * u^6 * v - 7 * b^5 * u * v^6)
def polarCoeff6 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (42 * a^6 * u^5 * v + a^6 * v^6 + 42 * a^5 * b * u^6 + 36 * a^5 * b * u * v^5 + 225 * a^4
    * b^2 * u^2 * v^4 + 400 * a^3 * b^3 * u^3 * v^3 + 225 * a^2 * b^4 * u^4 * v^2 + 36 * a * b^5 *
    u^5 * v - 42 * a * b^5 * v^6 + b^6 * u^6 - 42 * b^6 * u * v^5)
def polar (P Q : Point) : Form ℝ :=
  ⟨Z P, polarCoeff1 P Q, polarCoeff2 P Q, polarCoeff3 P Q, polarCoeff4 P Q, polarCoeff5 P Q,
   polarCoeff6 P Q,
   polarCoeff5 Q P, polarCoeff4 Q P, polarCoeff3 Q P, polarCoeff2 Q P, polarCoeff1 Q P, Z Q⟩
variable (P Q : Point)
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma syzygy : Z P ^ 5 + Y P ^ 3 + X P ^ 2 = 0 := by
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t65 er001t66 (hintsOfList [none,some [1,1]]) er001tc0
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma Z_dil (a : ℝ) : Z (dil a P) = a^12 * Z P := by
  exact equal_of_test (varsOfList (R := ℝ) 3 [a,P.u,P.v]) er001t85 er001t98 (hintsOfList [some [1,0,0],none,some [0,1,1]]) er001tc1
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma Y_dil (a : ℝ) : Y (dil a P) = a^20 * Y P := by
  exact equal_of_test (varsOfList (R := ℝ) 3 [a,P.u,P.v]) er001t121 er001t142 (hintsOfList [some [1,0,0],none,some [0,1,1]]) er001tc2
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma hessian :
    Y P * (det P Q)^2 = Z P * polarCoeff2 P Q - polarCoeff1 P Q ^ 2 := by
  exact equal_of_test (varsOfList (R := ℝ) 4 [Q.v,Q.u,P.u,P.v]) er001t174 er001t251 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er001tc3
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma jacobian :
    2 * (det P Q ^ 3 * X P) =
    Z P * (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q)
    - 2 * polarCoeff1 P Q * (Y P * det P Q ^ 2) := by
  exact equal_of_test (varsOfList (R := ℝ) 4 [Q.v,Q.u,P.u,P.v]) er001t276 er001t327 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er001tc4
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma transvectant :
    Z P * polarCoeff4 P Q - 4 * polarCoeff1 P Q * polarCoeff3 P Q + 3 * polarCoeff2 P Q ^ 2 = 0 := by
  exact equal_of_test (varsOfList (R := ℝ) 4 [Q.u,Q.v,P.u,P.v]) er001t452 er001t453 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er001tc5
def partner (P : Point) (a b : ℝ) : Point := add (dil a (WZ P)) (dil b (WY P))
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma det_partner (a b : ℝ) :
    det P (partner P a b) = a * Z P + b * Y P := by
  unfold partner
  exact equal_of_test (varsOfList (R := ℝ) 4 [a,b,P.u,P.v]) er001t501 er001t504 (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) er001tc6
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma Z_partner (a b : ℝ) :
    dil (Z P) (partner P a b) =
      add (dil (a * Z P + b * Y P) (WZ P)) (dil (-b * X P) P) := by
  unfold partner; apply Point.ext
  · exact equal_of_test (varsOfList (R := ℝ) 4 [a,b,P.u,P.v]) er001t505 er001t510 (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) er001tc7
  · exact equal_of_test (varsOfList (R := ℝ) 4 [a,b,P.u,P.v]) er001t511 er001t514 (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) er001tc8
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma Y_partner (a b : ℝ) :
    dil (Y P) (partner P a b) =
      add (dil (a * Z P + b * Y P) (WY P)) (dil (a * X P) P) := by
  unfold partner; apply Point.ext
  · exact equal_of_test (varsOfList (R := ℝ) 4 [a,b,P.u,P.v]) er001t515 er001t519 (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) er001tc9
  · exact equal_of_test (varsOfList (R := ℝ) 4 [a,b,P.v,P.u]) er001t551 er001t580 (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) er001tc10
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma Z_vector :
    dil (Z P) Q = add (dil (det P Q) (WZ P)) (dil (polarCoeff1 P Q) P) := by
  apply Point.ext
  · exact equal_of_test (varsOfList (R := ℝ) 4 [Q.u,Q.v,P.u,P.v]) er001t581 er001t587 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er001tc11
  · exact equal_of_test (varsOfList (R := ℝ) 4 [Q.v,Q.u,P.u,P.v]) er001t581 er001t590 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er001tc12
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma Y_vector :
    dil (2 * Y P * det P Q ^ 2) Q =
      add (dil 2 (dil (det P Q ^ 2 * det P Q) (WY P)))
        (dil (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q) P) := by
  apply Point.ext
  · exact equal_of_test (varsOfList (R := ℝ) 4 [Q.v,Q.u,P.u,P.v]) er001t593 er001t598 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er001tc13
  · exact equal_of_test (varsOfList (R := ℝ) 4 [Q.v,Q.u,P.u,P.v]) er001t599 er001t603 (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) er001tc14
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma swap_polar : polar Q P = (polar P Q).swap := by
  (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZ, chartY, polar])
  exact equal_of_test (varsOfList (R := ℝ) 4 [P.u,Q.u,Q.v,P.v]) er001t656 er001t701 (hintsOfList [none,none,some [0,1,1,0],some [1,0,0,1]]) er001tc15
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma scale_polar (a : ℝ) : polar P (dil a Q) = (polar P Q).scale a := by
  (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZ, chartY, polar])
  · exact equal_of_test (varsOfList (R := ℝ) 3 [a,P.u,P.v]) er001t97 er001t703 (hintsOfList [some [1,0,0],none,some [0,1,1]]) er001tc16
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,Q.u,Q.v,P.u,P.v]) er001t742 er001t764 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc17
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,Q.u,Q.v,P.u,P.v]) er001t801 er001t832 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc18
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,Q.u,Q.v,P.u,P.v]) er001t876 er001t914 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc19
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,Q.u,Q.v,P.u,P.v]) er001t963 er001t1006 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc20
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,Q.u,Q.v,P.u,P.v]) er001t1054 er001t1100 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc21
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,Q.u,P.u,P.v,Q.v]) er001t1157 er001t1205 (hintsOfList [some [1,0,0,0,0],none,none,some [0,0,1,1,0],some [0,1,0,0,1]]) er001tc22
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,P.u,P.v,Q.u,Q.v]) er001t1241 er001t1243 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc23
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,P.u,P.v,Q.u,Q.v]) er001t1270 er001t1272 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc24
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,P.u,P.v,Q.u,Q.v]) er001t1296 er001t1298 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc25
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,P.u,P.v,Q.u,Q.v]) er001t1319 er001t1321 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc26
  · exact equal_of_test (varsOfList (R := ℝ) 5 [a,P.u,P.v,Q.u,Q.v]) er001t1339 er001t1341 (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) er001tc27
  · exact equal_of_test (varsOfList (R := ℝ) 3 [a,Q.u,Q.v]) er001t85 er001t98 (hintsOfList [some [1,0,0],none,some [0,1,1]]) er001tc28
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma shear_polar (a : ℝ) :
    polar P (add Q (dil a P)) = (polar P Q).shear a := by
  (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZ, chartY, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]))
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t1365 er001t1389 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc29
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t1418 er001t1443 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc30
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t1479 er001t1514 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc31
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t1555 er001t1599 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc32
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t1643 er001t1693 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc33
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t1740 er001t1805 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc34
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t1849 er001t1898 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc35
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t1939 er001t1990 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc36
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t2026 er001t2076 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc37
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,a,Q.v,P.u,P.v]) er001t2105 er001t2157 (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) er001tc38
  · exact equal_of_test (varsOfList (R := ℝ) 5 [P.u,Q.u,a,Q.v,P.v]) er001t2187 er001t2526 (hintsOfList [none,none,none,some [0,1,1,1,0],some [1,0,-1,0,1]]) er001tc39
  · exact equal_of_test (varsOfList (R := ℝ) 5 [Q.u,P.u,Q.v,P.v,a]) er001t2541 er001t2780 (hintsOfList [none,none,none,some [1,1,1,1,0],some [1,0,1,0,1]]) er001tc40
private theorem fields {f g : Form ℝ}
    (h0 : f.a0 = g.a0)
    (h1 : f.a1 = g.a1)
    (h2 : f.a2 = g.a2)
    (h3 : f.a3 = g.a3)
    (h4 : f.a4 = g.a4)
    (h5 : f.a5 = g.a5)
    (h6 : f.a6 = g.a6)
    (h7 : f.a7 = g.a7)
    (h8 : f.a8 = g.a8)
    (h9 : f.a9 = g.a9)
    (h10 : f.a10 = g.a10)
    (h11 : f.a11 = g.a11)
    (h12 : f.a12 = g.a12)
    : f = g := by
  apply Form.ext
  intro i
  cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
set_option maxHeartbeats 400000 in
private lemma test_WZ1 :
    (polar P (WZ P)).a1 = (chartZ (X P) (Y P) (Z P)).a1 := by
  dsimp only [polar, chartZ]

  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t2817 er001t66 (hintsOfList [none,some [1,1]]) er001tc41
set_option maxHeartbeats 400000 in
private lemma test_WZ2 :
    (polar P (WZ P)).a2 = (chartZ (X P) (Y P) (Z P)).a2 := by
  dsimp only [polar, chartZ]

  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t2854 er001t2855 (hintsOfList [none,some [1,1]]) er001tc42
set_option maxHeartbeats 400000 in
private lemma test_WZ3 :
    (polar P (WZ P)).a3 = (chartZ (X P) (Y P) (Z P)).a3 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t2899 er001t2901 (hintsOfList [none,some [1,1]]) er001tc43
set_option maxHeartbeats 400000 in
private lemma test_WZ4 :
    (polar P (WZ P)).a4 = (chartZ (X P) (Y P) (Z P)).a4 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t2950 er001t2954 (hintsOfList [none,some [1,1]]) er001tc44
set_option maxHeartbeats 400000 in
private lemma test_WZ5 :
    (polar P (WZ P)).a5 = (chartZ (X P) (Y P) (Z P)).a5 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3002 er001t3006 (hintsOfList [none,some [1,1]]) er001tc45
set_option maxHeartbeats 400000 in
private lemma test_WZ6 :
    (polar P (WZ P)).a6 = (chartZ (X P) (Y P) (Z P)).a6 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3057 er001t3064 (hintsOfList [none,some [1,1]]) er001tc46
set_option maxHeartbeats 400000 in
private lemma test_WZ7 :
    (polar P (WZ P)).a7 = (chartZ (X P) (Y P) (Z P)).a7 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3108 er001t3112 (hintsOfList [none,some [1,1]]) er001tc47
set_option maxHeartbeats 400000 in
private lemma test_WZ8 :
    (polar P (WZ P)).a8 = (chartZ (X P) (Y P) (Z P)).a8 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3153 er001t3161 (hintsOfList [none,some [1,1]]) er001tc48
set_option maxHeartbeats 400000 in
private lemma test_WZ9 :
    (polar P (WZ P)).a9 = (chartZ (X P) (Y P) (Z P)).a9 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3197 er001t3205 (hintsOfList [none,some [1,1]]) er001tc49
set_option maxHeartbeats 400000 in
private lemma test_WZ10 :
    (polar P (WZ P)).a10 = (chartZ (X P) (Y P) (Z P)).a10 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3234 er001t3241 (hintsOfList [none,some [1,1]]) er001tc50
set_option maxHeartbeats 400000 in
private lemma test_WZ11 :
    (polar P (WZ P)).a11 = (chartZ (X P) (Y P) (Z P)).a11 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3262 er001t3269 (hintsOfList [none,some [1,1]]) er001tc51
set_option maxHeartbeats 400000 in
private lemma test_WZ12 :
    (polar P (WZ P)).a12 = (chartZ (X P) (Y P) (Z P)).a12 := by
  dsimp only [polar, chartZ]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3276 er001t3288 (hintsOfList [none,some [1,1]]) er001tc52
lemma polar_WZ : polar P (WZ P) = chartZ (X P) (Y P) (Z P) := by
  apply fields
  · exact Eq.refl (Z P)
  · exact test_WZ1 P
  · exact test_WZ2 P
  · exact test_WZ3 P
  · exact test_WZ4 P
  · exact test_WZ5 P
  · exact test_WZ6 P
  · exact test_WZ7 P
  · exact test_WZ8 P
  · exact test_WZ9 P
  · exact test_WZ10 P
  · exact test_WZ11 P
  · exact test_WZ12 P
set_option maxHeartbeats 400000 in
private lemma test_WY1 :
    (polar P (WY P)).a1 = (chartY (X P) (Y P) (Z P)).a1 := by
  dsimp only [polar, chartY]

  exact equal_of_test (varsOfList (R := ℝ) 2 [P.v,P.u]) er001t3333 er001t3349 (hintsOfList [none,some [1,1]]) er001tc53
set_option maxHeartbeats 400000 in
private lemma test_WY2 :
    (polar P (WY P)).a2 = (chartY (X P) (Y P) (Z P)).a2 := by
  dsimp only [polar, chartY]

  exact equal_of_test (varsOfList (R := ℝ) 2 [P.v,P.u]) er001t3378 er001t3387 (hintsOfList [none,some [1,1]]) er001tc54
set_option maxHeartbeats 400000 in
private lemma test_WY3 :
    (polar P (WY P)).a3 = (chartY (X P) (Y P) (Z P)).a3 := by
  dsimp only [polar, chartY]

  exact equal_of_test (varsOfList (R := ℝ) 2 [P.v,P.u]) er001t3423 er001t3425 (hintsOfList [none,some [1,1]]) er001tc55
set_option maxHeartbeats 400000 in
private lemma test_WY4 :
    (polar P (WY P)).a4 = (chartY (X P) (Y P) (Z P)).a4 := by
  dsimp only [polar, chartY]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.v,P.u]) er001t3466 er001t3483 (hintsOfList [none,some [1,1]]) er001tc56
set_option maxHeartbeats 400000 in
private lemma test_WY5 :
    (polar P (WY P)).a5 = (chartY (X P) (Y P) (Z P)).a5 := by
  dsimp only [polar, chartY]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.v,P.u]) er001t3527 er001t3534 (hintsOfList [none,some [1,1]]) er001tc57
set_option maxHeartbeats 400000 in
private lemma test_WY6 :
    (polar P (WY P)).a6 = (chartY (X P) (Y P) (Z P)).a6 := by
  dsimp only [polar, chartY]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.v,P.u]) er001t3581 er001t3592 (hintsOfList [none,some [1,1]]) er001tc58
set_option maxHeartbeats 400000 in
private lemma test_WY7 :
    (polar P (WY P)).a7 = (chartY (X P) (Y P) (Z P)).a7 := by
  dsimp only [polar, chartY]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3651 er001t3658 (hintsOfList [none,some [1,1]]) er001tc59
set_option maxHeartbeats 400000 in
private lemma test_WY8 :
    (polar P (WY P)).a8 = (chartY (X P) (Y P) (Z P)).a8 := by
  dsimp only [polar, chartY]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3685 er001t3697 (hintsOfList [none,some [1,1]]) er001tc60
set_option maxHeartbeats 400000 in
private lemma test_WY9 :
    (polar P (WY P)).a9 = (chartY (X P) (Y P) (Z P)).a9 := by
  dsimp only [polar, chartY]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3721 er001t3734 (hintsOfList [none,some [1,1]]) er001tc61
set_option maxHeartbeats 400000 in
private lemma test_WY10 :
    (polar P (WY P)).a10 = (chartY (X P) (Y P) (Z P)).a10 := by
  dsimp only [polar, chartY]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3755 er001t3769 (hintsOfList [none,some [1,1]]) er001tc62
set_option maxHeartbeats 400000 in
private lemma test_WY11 :
    (polar P (WY P)).a11 = (chartY (X P) (Y P) (Z P)).a11 := by
  dsimp only [polar, chartY]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.u,P.v]) er001t3787 er001t3802 (hintsOfList [none,some [1,1]]) er001tc63
set_option maxHeartbeats 400000 in
private lemma test_WY12 :
    (polar P (WY P)).a12 = (chartY (X P) (Y P) (Z P)).a12 := by
  dsimp only [polar, chartY]
  try simp only [nsmul_eq_mul, Nat.cast_ofNat] at *
  exact equal_of_test (varsOfList (R := ℝ) 2 [P.v,P.u]) er001t3811 er001t3828 (hintsOfList [none,some [1,1]]) er001tc64
lemma polar_WY : polar P (WY P) = chartY (X P) (Y P) (Z P) := by
  apply fields
  · exact Eq.refl (Z P)
  · exact test_WY1 P
  · exact test_WY2 P
  · exact test_WY3 P
  · exact test_WY4 P
  · exact test_WY5 P
  · exact test_WY6 P
  · exact test_WY7 P
  · exact test_WY8 P
  · exact test_WY9 P
  · exact test_WY10 P
  · exact test_WY11 P
  · exact test_WY12 P
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma eval_polar (m : ℝ) (n : ℕ) :
    (polar P Q).eval m n =
      (Z (add (dil m P) (dil n Q)), Y (add (dil m P) (dil n Q)) * det P Q ^ 2) := by
  apply Prod.ext <;>
    simp only [polar, Form.eval, Form.hor10, nsmul_eq_mul, Nat.cast_ofNat] <;>
    generalize (n : ℝ) = t
  · exact equal_of_test (varsOfList (R := ℝ) 6 [P.u,P.v,Q.u,Q.v,m,t]) er001t4421 er001t4438 (hintsOfList [none,none,none,some [1,1,1,1,0,0],some [-1,-1,0,0,1,0],some [1,1,0,0,0,1]]) er001tc65
  · exact equal_of_test (varsOfList (R := ℝ) 6 [m,t,P.u,P.v,Q.u,Q.v]) er001t4893 er001t4927 (hintsOfList [none,some [1,1,0,0,0,0],none,some [-1,0,1,1,0,0],none,some [1,0,0,0,1,1]]) er001tc66
private lemma scale_one (v : Form ℝ) : v.scale 1 = v := by
  refine Form.ext fun i => ?_
  rw [Form.get_scale, one_pow, one_mul]
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma scale_chartZ (x y z : ℝ) {a : ℝ} (ha : a^2 = 1) :
    (chartZ x y z).scale a = chartZ (a * x) y z := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl
  · rw [scale_one, one_mul]
  · (apply fields <;> dsimp only [ Form.shear, Form.scale, Form.swap, chartZ, chartY, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]))
    · exact equal_of_test (varsOfList (R := ℝ) 1 [z]) er001t4932 er001t4931 (hintsOfList [some [1]]) er001tc67
    · exact equal_of_test (varsOfList (R := ℝ) 0 []) er001t4937 er001t4936 (hintsOfList []) er001tc68
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t4942 er001t4941 (hintsOfList [some [1,0],some [0,1]]) er001tc69
    · exact equal_of_test (varsOfList (R := ℝ) 2 [x,z]) er001t4945 er001t4948 (hintsOfList [some [1,0],some [0,1]]) er001tc70
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t4953 er001t4952 (hintsOfList [some [1,0],some [0,1]]) er001tc71
    · exact equal_of_test (varsOfList (R := ℝ) 3 [x,y,z]) er001t4961 er001t4966 (hintsOfList [some [1,0,0],some [0,1,0],some [0,0,1]]) er001tc72
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t4972 er001t4971 (hintsOfList [none,some [5,3]]) er001tc73
    · exact equal_of_test (varsOfList (R := ℝ) 3 [x,y,z]) er001t4979 er001t4982 (hintsOfList [some [1,0,0],some [0,1,0],some [0,0,1]]) er001tc74
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t4990 er001t4989 (hintsOfList [none,some [5,3]]) er001tc75
    · exact equal_of_test (varsOfList (R := ℝ) 3 [x,y,z]) er001t5002 er001t5009 (hintsOfList [some [1,0,0],none,some [0,5,3]]) er001tc76
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t5016 er001t5015 (hintsOfList [none,some [5,3]]) er001tc77
    · exact equal_of_test (varsOfList (R := ℝ) 3 [x,y,z]) er001t5027 er001t5033 (hintsOfList [some [1,0,0],none,some [0,5,3]]) er001tc78
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t5043 er001t5042 (hintsOfList [none,some [5,3]]) er001tc79
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma scale_chartY (x y z : ℝ) {a : ℝ} (ha : a^2 = 1) :
    (chartY x y z).scale a = chartY (a * x) y z := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl
  · rw [scale_one, one_mul]
  · (apply fields <;> dsimp only [ Form.shear, Form.scale, Form.swap, chartZ, chartY, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]))
    · exact equal_of_test (varsOfList (R := ℝ) 1 [z]) er001t4932 er001t4931 (hintsOfList [some [1]]) er001tc80
    · exact equal_of_test (varsOfList (R := ℝ) 1 [x]) er001t5046 er001t5048 (hintsOfList [some [1]]) er001tc81
    · exact equal_of_test (varsOfList (R := ℝ) 1 [z]) er001t5052 er001t5051 (hintsOfList [some [1]]) er001tc82
    · exact equal_of_test (varsOfList (R := ℝ) 2 [x,z]) er001t5054 er001t5055 (hintsOfList [some [1,0],some [0,1]]) er001tc83
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t5059 er001t5058 (hintsOfList [none,some [5,3]]) er001tc84
    · exact equal_of_test (varsOfList (R := ℝ) 3 [x,y,z]) er001t5064 er001t5067 (hintsOfList [some [1,0,0],none,some [0,5,3]]) er001tc85
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t5075 er001t5074 (hintsOfList [none,some [5,3]]) er001tc86
    · exact equal_of_test (varsOfList (R := ℝ) 3 [x,y,z]) er001t5083 er001t5087 (hintsOfList [some [1,0,0],none,some [0,5,3]]) er001tc87
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t5096 er001t5095 (hintsOfList [none,some [5,3]]) er001tc88
    · exact equal_of_test (varsOfList (R := ℝ) 3 [x,y,z]) er001t5110 er001t5118 (hintsOfList [some [1,0,0],none,some [0,5,3]]) er001tc89
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t5129 er001t5128 (hintsOfList [none,some [5,3]]) er001tc90
    · exact equal_of_test (varsOfList (R := ℝ) 3 [x,y,z]) er001t5144 er001t5155 (hintsOfList [some [1,0,0],none,some [0,5,3]]) er001tc91
    · exact equal_of_test (varsOfList (R := ℝ) 2 [y,z]) er001t5168 er001t5167 (hintsOfList [none,some [5,3]]) er001tc92
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma recoverZ (h : det P Q ^ 2 = 1) :
    (polar P Q).scale (Z P) =
      (chartZ (det P Q * X P) (Y P) (Z P)).shear (polarCoeff1 P Q) := by
  rw [← scale_polar, Z_vector, shear_polar, scale_polar, polar_WZ, scale_chartZ _ _ _ h]
set_option maxRecDepth 1024 in
set_option maxHeartbeats 750000 in
lemma recoverY (h : det P Q ^ 2 = 1) :
    (polar P Q).scale (2 * Y P) =
      ((chartY (det P Q * X P) (Y P) (Z P)).scale 2).shear
        (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q) := by
  have e := Y_vector P Q
  rw [h, mul_one, one_mul] at e
  rw [← scale_polar, e, shear_polar, scale_polar, scale_polar, polar_WY, scale_chartY _ _ _ h]
end
end OAI.NumberTheory.Beal.Edwards
end
end

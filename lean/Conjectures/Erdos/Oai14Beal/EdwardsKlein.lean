import Mathlib.Tactic.NormNum
import Conjectures.Erdos.Oai14Beal.EdwardsIdentities
import Conjectures.Erdos.Oai14Beal.EdwardsPart01
import Mathlib.Basic.Real.Basic

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
open OAI.NumberTheory.Beal.Tactic.PackedRing

/- OAI/NumberTheory/Beal/Edwards/Klein.lean -/
section
section

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

structure Point where
  u : ℝ
  v : ℝ

theorem Point.ext {first second : Point}
    (e0 : first.u = second.u)
    (e1 : first.v = second.v) : first = second := by
  cases first; cases second; simp_all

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

lemma syzygy : Z P ^ 5 + Y P ^ 3 + X P ^ 2 = 0 := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq0_0 ([P.u, P.v] : List ℝ)

lemma Z_dil (a : ℝ) : Z (dil a P) = a^12 * Z P := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq1_0 ([a, P.u, P.v] : List ℝ)

lemma Y_dil (a : ℝ) : Y (dil a P) = a^20 * Y P := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq2_0 ([a, P.u, P.v] : List ℝ)

lemma hessian :
    Y P * (det P Q)^2 = Z P * polarCoeff2 P Q - polarCoeff1 P Q ^ 2 := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq3_0 ([Q.v, Q.u, P.u, P.v] : List ℝ)

lemma jacobian :
    2 * (det P Q ^ 3 * X P) =
    Z P * (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q)
    - 2 * polarCoeff1 P Q * (Y P * det P Q ^ 2) := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq4_0 ([Q.v, Q.u, P.u, P.v] : List ℝ)

lemma transvectant :
    Z P * polarCoeff4 P Q - 4 * polarCoeff1 P Q * polarCoeff3 P Q + 3 * polarCoeff2 P Q ^ 2 = 0 := by
  (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq5_0 ([Q.u, Q.v, P.u, P.v] : List ℝ)

def partner (P : Point) (a b : ℝ) : Point := add (dil a (WZ P)) (dil b (WY P))

lemma det_partner (a b : ℝ) :
    det P (partner P a b) = a * Z P + b * Y P := by
  unfold partner
  (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq6_0 ([a, b, P.u, P.v] : List ℝ)

lemma Z_partner (a b : ℝ) :
    dil (Z P) (partner P a b) =
      add (dil (a * Z P + b * Y P) (WZ P)) (dil (-b * X P) P) := by
  unfold partner; apply Point.ext <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq7_0 ([a, b, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq7_1 ([a, b, P.u, P.v] : List ℝ)

lemma Y_partner (a b : ℝ) :
    dil (Y P) (partner P a b) =
      add (dil (a * Z P + b * Y P) (WY P)) (dil (a * X P) P) := by
  unfold partner; apply Point.ext <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq8_0 ([a, b, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq8_1 ([a, b, P.v, P.u] : List ℝ)

lemma Z_vector :
    dil (Z P) Q = add (dil (det P Q) (WZ P)) (dil (polarCoeff1 P Q) P) := by
  apply Point.ext <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq9_0 ([Q.u, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq9_1 ([Q.v, Q.u, P.u, P.v] : List ℝ)

lemma Y_vector :
    dil (2 * Y P * det P Q ^ 2) Q =
      add (dil 2 (dil (det P Q ^ 2 * det P Q) (WY P)))
        (dil (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q) P) := by
  apply Point.ext <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq10_0 ([Q.v, Q.u, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq10_1 ([Q.v, Q.u, P.u, P.v] : List ℝ)

lemma swap_polar : polar Q P = (polar P Q).swap := by (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZ, chartY, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq11_0 ([P.u, Q.u, Q.v, P.v] : List ℝ))

lemma scale_polar (a : ℝ) : polar P (dil a Q) = (polar P Q).scale a := by (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZ, chartY, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq12_0 ([a, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq12_1 ([a, Q.u, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq12_2 ([a, Q.u, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq12_3 ([a, Q.u, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq12_4 ([a, Q.u, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq12_5 ([a, Q.u, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq12_6 ([a, Q.u, P.u, P.v, Q.v] : List ℝ); exact EdwardsIdentities.eq12_7 ([a, P.u, P.v, Q.u, Q.v] : List ℝ); exact EdwardsIdentities.eq12_8 ([a, P.u, P.v, Q.u, Q.v] : List ℝ); exact EdwardsIdentities.eq12_9 ([a, P.u, P.v, Q.u, Q.v] : List ℝ); exact EdwardsIdentities.eq12_10 ([a, P.u, P.v, Q.u, Q.v] : List ℝ); exact EdwardsIdentities.eq12_11 ([a, P.u, P.v, Q.u, Q.v] : List ℝ); exact EdwardsIdentities.eq12_12 ([a, Q.u, Q.v] : List ℝ))

lemma shear_polar (a : ℝ) :
    polar P (add Q (dil a P)) = (polar P Q).shear a := by (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZ, chartY, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq13_0 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_1 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_2 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_3 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_4 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_5 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_6 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_7 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_8 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_9 ([Q.u, a, Q.v, P.u, P.v] : List ℝ); exact EdwardsIdentities.eq13_10 ([P.u, Q.u, a, Q.v, P.v] : List ℝ); exact EdwardsIdentities.eq13_11 ([Q.u, P.u, Q.v, P.v, a] : List ℝ))


private def chartZRing {A : Type} [CommRing A] (x y z : A) : Form A :=
  ⟨z,
   0,
   y * z,
   (2 : A) * (x * z),
   -((3 : A) * (y^2 * z)),
   -((4 : A) * (x * y * z)),
   (35 : A) * (y^3 * z) + (80 : A) * z^6,
   (6 : A) * (x * y^2 * z),
   -((7 : A) * (y^4 * z)) + (128 : A) * (y * z^6),
   -((8 : A) * (x * y^3 * z)) + (640 : A) * (x * z^6),
   (9 : A) * (y^5 * z) - (2016 : A) * (y^2 * z^6),
   (10 : A) * (x * y^4 * z) - (5120 : A) * (x * y * z^6),
   -((11 : A) * (y^6 * z)) + (11264 : A) * (y^3 * z^6) + (102400 : A) * z^11⟩

private theorem chartZ_ring {A : Type} [CommRing A] (x y z : A) :
    chartZ x y z = chartZRing x y z := by
  simp only [chartZ, chartZRing, nsmul_eq_mul, Nat.cast_ofNat]

private def chartYRing {A : Type} [CommRing A] (x y z : A) : Form A :=
  ⟨z,
   -x,
   -(z^4),
   x * z^3,
   (4 : A) * (y^3 * z^2) + z^7,
   -((12 : A) * (x * y^3 * z)) - x * z^6,
   -((144 : A) * y^6) - (196 : A) * (y^3 * z^5) - (7 : A) * z^10,
   (52 : A) * (x * y^3 * z^4) + x * z^9,
   -((48 : A) * (y^6 * z^3)) + (88 : A) * (y^3 * z^8) + z^13,
   (432 : A) * (x * y^6 * z^2) - (136 : A) * (x * y^3 * z^7) - x * z^12,
   (3456 : A) * (y^9 * z) + (1232 : A) * (y^6 * z^6) - (200 : A) * (y^3 * z^11) - z^16,
   -((20736 : A) * (x * y^9)) - (3312 : A) * (x * y^6 * z^5) + (280 : A) * (x * y^3 * z^10) + x * z^15,
   -((98496 : A) * (y^9 * z^4)) - (6992 : A) * (y^6 * z^9) + (380 : A) * (y^3 * z^14) + z^19⟩

private theorem chartY_ring {A : Type} [CommRing A] (x y z : A) :
    chartY x y z = chartYRing x y z := by
  simp only [chartY, chartYRing, nsmul_eq_mul, Nat.cast_ofNat]

set_option maxRecDepth 50000 in
lemma polar_WZ : polar P (WZ P) = chartZ (X P) (Y P) (Z P) := by rw [chartZ_ring]; (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZRing, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq14_0 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_1 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_2 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_3 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_4 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_5 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_6 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_7 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_8 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_9 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_10 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq14_11 ([P.u, P.v] : List ℝ))

set_option maxRecDepth 50000 in
lemma polar_WY : polar P (WY P) = chartY (X P) (Y P) (Z P) := by rw [chartY_ring]; (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartYRing, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq15_0 ([P.v, P.u] : List ℝ); exact EdwardsIdentities.eq15_1 ([P.v, P.u] : List ℝ); exact EdwardsIdentities.eq15_2 ([P.v, P.u] : List ℝ); exact EdwardsIdentities.eq15_3 ([P.v, P.u] : List ℝ); exact EdwardsIdentities.eq15_4 ([P.v, P.u] : List ℝ); exact EdwardsIdentities.eq15_5 ([P.v, P.u] : List ℝ); exact EdwardsIdentities.eq15_6 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq15_7 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq15_8 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq15_9 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq15_10 ([P.u, P.v] : List ℝ); exact EdwardsIdentities.eq15_11 ([P.v, P.u] : List ℝ))

lemma eval_polar (m : ℝ) (n : ℕ) :
    (polar P Q).eval m n =
      (Z (add (dil m P) (dil n Q)), Y (add (dil m P) (dil n Q)) * det P Q ^ 2) := by
  apply Prod.ext <;>
    simp only [polar, Form.eval, Form.hor10, nsmul_eq_mul, Nat.cast_ofNat] <;>
    generalize (n : ℝ) = t <;>
    (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq16_0 ([P.u, P.v, Q.u, Q.v, m, t] : List ℝ); exact EdwardsIdentities.eq16_1 ([m, t, P.u, P.v, Q.u, Q.v] : List ℝ)

private lemma scale_one (v : Form ℝ) : v.scale 1 = v := by
  refine Form.ext fun i => ?_
  rw [Form.get_scale, one_pow, one_mul]

private theorem neg_chartZ {R : Type} [CommRing R] (x y z : R) :
    (chartZ x y z).scale (-1) = chartZ (-1 * x) y z := by
  refine Form.ext fun i => ?_
  rw [Form.get_scale, neg_one_pow_eq_pow_mod_two]
  cases i <;> simp only [Form.get, Slot.deg, chartZ, Nat.reduceMod, pow_zero,
    pow_one, one_mul, neg_mul, smul_neg, neg_neg, neg_add, neg_zero, sub_eq_add_neg, neg_eq_zero]

lemma scale_chartZ (x y z : ℝ) {a : ℝ} (ha : a^2 = 1) :
    (chartZ x y z).scale a = chartZ (a * x) y z := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl
  · rw [scale_one, one_mul]
  · exact neg_chartZ x y z


private theorem neg_chartY {R : Type} [CommRing R] (x y z : R) :
    (chartY x y z).scale (-1) = chartY (-1 * x) y z := by
  refine Form.ext fun i => ?_
  rw [Form.get_scale, neg_one_pow_eq_pow_mod_two]
  cases i <;> simp only [Form.get, Slot.deg, chartY, Nat.reduceMod, pow_zero,
    pow_one, one_mul, neg_mul, smul_neg, neg_neg, neg_add, neg_zero, sub_eq_add_neg, neg_eq_zero]

lemma scale_chartY (x y z : ℝ) {a : ℝ} (ha : a^2 = 1) :
    (chartY x y z).scale a = chartY (a * x) y z := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl
  · rw [scale_one, one_mul]
  · exact neg_chartY x y z


lemma recoverZ (h : det P Q ^ 2 = 1) :
    (polar P Q).scale (Z P) =
      (chartZ (det P Q * X P) (Y P) (Z P)).shear (polarCoeff1 P Q) := by
  rw [← scale_polar, Z_vector, shear_polar, scale_polar, polar_WZ, scale_chartZ _ _ _ h]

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

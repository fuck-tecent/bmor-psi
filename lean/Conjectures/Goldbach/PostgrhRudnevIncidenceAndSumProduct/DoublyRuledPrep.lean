import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Flecnode

namespace Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.DoublyRuled

open MvPolynomial Polynomial Finset BigOperators
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Flecnode

noncomputable section

variable {K : Type*} [Field K]

/-! ### Part 1: Coefficient-wise derivations on `(Poly3 K)[T]` and `((Poly3 K)[T])[u]` -/

/-- Apply an additive map `φ : R → R` preserving `0` coefficient-wise to `P : R[X]`. -/
def mapCoeff {R : Type*} [CommRing R] (φ : R → R) (_h0 : φ 0 = 0) (P : R[X]) : R[X] :=
  ∑ n ∈ P.support, Polynomial.monomial n (φ (P.coeff n))

lemma coeff_mapCoeff {R : Type*} [CommRing R] (φ : R → R) (h0 : φ 0 = 0) (P : R[X]) (n : ℕ) :
    (mapCoeff φ h0 P).coeff n = φ (P.coeff n) := by
  classical
  unfold mapCoeff
  have hsc : (∑ k ∈ P.support, Polynomial.monomial k (φ (P.coeff k))).coeff n =
      ∑ k ∈ P.support, (Polynomial.monomial k (φ (P.coeff k))).coeff n := by simp
  rw [hsc]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_ite_eq' P.support n (fun k => φ (P.coeff k)), if_pos hn]
  · rw [Finset.sum_ite_eq' P.support n (fun k => φ (P.coeff k)), if_neg hn,
      Polynomial.notMem_support_iff.mp hn, h0]

lemma mapCoeff_add {R : Type*} [CommRing R] (φ : R → R) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (P Q : R[X]) :
    mapCoeff φ h0 (P + Q) = mapCoeff φ h0 P + mapCoeff φ h0 Q := by
  ext n; simp [coeff_mapCoeff, hadd]

lemma mapCoeff_neg {R : Type*} [CommRing R] (φ : R → R) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (P : R[X]) :
    mapCoeff φ h0 (-P) = -mapCoeff φ h0 P := by
  have hneg : ∀ a, φ (-a) = -φ a := fun a => by
    have := hadd (-a) a; rw [neg_add_cancel, h0] at this; exact eq_neg_of_add_eq_zero_left this.symm
  ext n; simp [coeff_mapCoeff, hneg]

lemma mapCoeff_sub {R : Type*} [CommRing R] (φ : R → R) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (P Q : R[X]) :
    mapCoeff φ h0 (P - Q) = mapCoeff φ h0 P - mapCoeff φ h0 Q := by
  rw [sub_eq_add_neg, mapCoeff_add _ _ hadd, mapCoeff_neg _ _ hadd, sub_eq_add_neg]

lemma mapCoeff_C {R : Type*} [CommRing R] (φ : R → R) (h0 : φ 0 = 0) (c : R) :
    mapCoeff φ h0 (Polynomial.C c) = Polynomial.C (φ c) := by
  ext n
  rw [coeff_mapCoeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp [h0]

lemma mapCoeff_X {R : Type*} [CommRing R] (φ : R → R) (h0 : φ 0 = 0) (h1 : φ 1 = 0) :
    mapCoeff φ h0 Polynomial.X = 0 := by
  ext n
  rw [coeff_mapCoeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp [h0, h1]

lemma mapCoeff_mul {R : Type*} [CommRing R] (φ : R → R) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (hmul : ∀ a b, φ (a * b) = a * φ b + b * φ a)
    (P Q : R[X]) :
    mapCoeff φ h0 (P * Q) = P * mapCoeff φ h0 Q + Q * mapCoeff φ h0 P := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → R), φ (∑ i ∈ s, g i) = ∑ i ∈ s, φ (g i) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  ext n
  rw [coeff_mapCoeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, hsum]
  simp only [hmul, coeff_mapCoeff, Finset.sum_add_distrib]
  congr 1
  have hsw : (∑ p ∈ Finset.antidiagonal n, Q.coeff p.2 * φ (P.coeff p.1)) =
      ∑ p ∈ Finset.antidiagonal n, Q.coeff p.1 * φ (P.coeff p.2) :=
    Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => Q.coeff p.1 * φ (P.coeff p.2))
  exact hsw

lemma coeff_mul_X_eq {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (P * Polynomial.X).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ m => simp

private lemma coeff_X_mul_eq {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (Polynomial.X * P).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
  rw [mul_comm]; exact coeff_mul_X_eq P k

private lemma DxPoly_zero (f : Poly3 K) : DxPoly f 0 = 0 := by
  unfold DxPoly fx fz; simp

private lemma DyPoly_zero (f : Poly3 K) : DyPoly f 0 = 0 := by
  unfold DyPoly fy fz; simp

private lemma DxPoly_one (f : Poly3 K) : DxPoly f 1 = 0 := by
  unfold DxPoly fx fz; simp

private lemma DyPoly_one (f : Poly3 K) : DyPoly f 1 = 0 := by
  unfold DyPoly fy fz; simp

/-- Polynomial derivation `DT f = DxPoly f + T * DyPoly f` on `(Poly3 K)[T]` with `DT f T = 0`. -/
def DT (f : Poly3 K) (P : (Poly3 K)[X]) : (Poly3 K)[X] :=
  mapCoeff (DxPoly f) (DxPoly_zero f) P + Polynomial.X * mapCoeff (DyPoly f) (DyPoly_zero f) P

lemma DT_zero (f : Poly3 K) : DT f 0 = 0 := by
  ext n
  unfold DT
  rw [Polynomial.coeff_add, coeff_mapCoeff, mul_comm Polynomial.X, coeff_mul_X_eq]
  cases n <;> simp [coeff_mapCoeff, DxPoly_zero, DyPoly_zero]

lemma DT_add (f : Poly3 K) (P Q : (Poly3 K)[X]) : DT f (P + Q) = DT f P + DT f Q := by
  unfold DT
  rw [mapCoeff_add _ _ (DxPoly_add f), mapCoeff_add _ _ (DyPoly_add f)]
  ring

lemma DT_sub (f : Poly3 K) (P Q : (Poly3 K)[X]) : DT f (P - Q) = DT f P - DT f Q := by
  unfold DT
  rw [mapCoeff_sub _ _ (DxPoly_add f), mapCoeff_sub _ _ (DyPoly_add f)]
  ring

lemma DT_mul (f : Poly3 K) (P Q : (Poly3 K)[X]) : DT f (P * Q) = P * DT f Q + Q * DT f P := by
  unfold DT
  rw [mapCoeff_mul _ _ (DxPoly_add f) (DxPoly_mul f),
      mapCoeff_mul _ _ (DyPoly_add f) (DyPoly_mul f)]
  ring

lemma DT_C (f c : Poly3 K) :
    DT f (Polynomial.C c) = Polynomial.C (DxPoly f c) + Polynomial.X * Polynomial.C (DyPoly f c) := by
  unfold DT
  rw [mapCoeff_C, mapCoeff_C]

lemma DT_X (f : Poly3 K) : DT f Polynomial.X = 0 := by
  unfold DT
  rw [mapCoeff_X _ _ (DxPoly_one f), mapCoeff_X _ _ (DyPoly_one f)]
  ring

lemma DT_one (f : Poly3 K) : DT f 1 = 0 := by
  rw [← Polynomial.C_1, DT_C, DxPoly_one, DyPoly_one]
  simp

lemma DT_C_self (f : Poly3 K) : DT f (Polynomial.C f) = 0 := by
  rw [DT_C, DxPoly_self, DyPoly_self]
  simp

lemma DT_pow (f : Poly3 K) (P : (Poly3 K)[X]) (n : ℕ) :
    DT f (P ^ n) = (n : (Poly3 K)[X]) * P ^ (n - 1) * DT f P := by
  induction n with
  | zero => simp [DT_one]
  | succ n ih =>
    rw [pow_succ, DT_mul, ih]
    cases n with
    | zero => simp [DT_one]
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ P m]
      ring

/-- Second fundamental form quadratic `Q2(T) = R0 + 2 S0 T + T0 T^2` in `(Poly3 K)[T]`. -/
def Q2Poly (f : Poly3 K) : (Poly3 K)[X] :=
  Polynomial.C (R0 f) + 2 * Polynomial.C (S0 f) * Polynomial.X + Polynomial.C (T0 f) * Polynomial.X ^ 2

/-- Third-order cubic `Q3(T) = A0 + 3 B0 T + 3 C0 T^2 + D0 T^3` in `(Poly3 K)[T]`. -/
def Q3Poly (f : Poly3 K) : (Poly3 K)[X] :=
  Polynomial.C (A0 f) + 3 * Polynomial.C (B0 f) * Polynomial.X +
  3 * Polynomial.C (C0 f) * Polynomial.X ^ 2 + Polynomial.C (D0 f) * Polynomial.X ^ 3

/-- Exact differential identity: `C(fz) * DT(Q2) - 3 * DT(C(fz)) * Q2 = Q3`. -/
lemma DT_Q2Poly_eq_Q3Poly (f : Poly3 K) :
    Polynomial.C (fz f) * DT f (Q2Poly f) - 3 * DT f (Polynomial.C (fz f)) * Q2Poly f = Q3Poly f := by
  have h2 : DT f (2 : (Poly3 K)[X]) = 0 := by
    have : (2 : (Poly3 K)[X]) = 1 + 1 := by ring
    rw [this, DT_add, DT_one, add_zero]
  have hX2 : DT f (Polynomial.X ^ 2 : (Poly3 K)[X]) = 0 := by
    rw [DT_pow, DT_X, mul_zero]
  have hDT_Q2 : DT f (Q2Poly f) =
      DT f (Polynomial.C (R0 f)) + 2 * DT f (Polynomial.C (S0 f)) * Polynomial.X +
      DT f (Polynomial.C (T0 f)) * Polynomial.X ^ 2 := by
    unfold Q2Poly
    rw [DT_add, DT_add, DT_mul, DT_mul, DT_mul, h2, DT_X, hX2]
    ring
  rw [hDT_Q2, DT_C, DT_C, DT_C, DT_C]
  unfold Q2Poly Q3Poly
  have hB := Dx_S0_eq_B0 f
  have hC := Dx_T0_eq_C0 f
  have hA : fz f * DxPoly f (R0 f) - 3 * R0 f * DxPoly f (fz f) = A0 f := rfl
  have hB' : fz f * DyPoly f (R0 f) - 3 * R0 f * DyPoly f (fz f) = B0 f := rfl
  have hC' : fz f * DyPoly f (S0 f) - 3 * S0 f * DyPoly f (fz f) = C0 f := rfl
  have hD : fz f * DyPoly f (T0 f) - 3 * T0 f * DyPoly f (fz f) = D0 f := rfl
  have hA_C := congrArg Polynomial.C hA
  have hB_C := congrArg Polynomial.C hB
  have hB'_C := congrArg Polynomial.C hB'
  have hC_C := congrArg Polynomial.C hC
  have hC'_C := congrArg Polynomial.C hC'
  have hD_C := congrArg Polynomial.C hD
  simp only [map_sub, map_mul, map_ofNat] at hA_C hB_C hB'_C hC_C hC'_C hD_C
  linear_combination hA_C + (hB'_C + 2 * hB_C) * Polynomial.X +
    (2 * hC'_C + hC_C) * Polynomial.X ^ 2 + hD_C * Polynomial.X ^ 3

/-- Polynomial pseudo-division identity in `(Poly3 K)[T]`. -/
lemma pseudo_div_Q3Poly_Q2Poly (f : Poly3 K) :
    Polynomial.C (T0 f) ^ 2 * Q3Poly f =
      (Polynomial.C (D0 f * T0 f) * Polynomial.X +
        Polynomial.C (3 * C0 f * T0 f - 2 * D0 f * S0 f)) * Q2Poly f +
      (Polynomial.C (L1Poly f) * Polynomial.X + Polynomial.C (L0Poly f)) := by
  unfold Q3Poly Q2Poly L1Poly L0Poly
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- Extend `DT f` coefficient-wise to `((Poly3 K)[T])[u]`. -/
def DTu (f : Poly3 K) (G : ((Poly3 K)[X])[X]) : ((Poly3 K)[X])[X] :=
  mapCoeff (DT f) (DT_zero f) G

lemma DTu_add (f : Poly3 K) (G H : ((Poly3 K)[X])[X]) :
    DTu f (G + H) = DTu f G + DTu f H :=
  mapCoeff_add _ _ (DT_add f) G H

lemma DTu_sub (f : Poly3 K) (G H : ((Poly3 K)[X])[X]) :
    DTu f (G - H) = DTu f G - DTu f H :=
  mapCoeff_sub _ _ (DT_add f) G H

lemma DTu_mul (f : Poly3 K) (G H : ((Poly3 K)[X])[X]) :
    DTu f (G * H) = G * DTu f H + H * DTu f G :=
  mapCoeff_mul _ _ (DT_add f) (DT_mul f) G H

lemma DTu_C (f : Poly3 K) (P : (Poly3 K)[X]) :
    DTu f (Polynomial.C P) = Polynomial.C (DT f P) :=
  mapCoeff_C _ _ P

lemma DTu_X (f : Poly3 K) : DTu f Polynomial.X = 0 :=
  mapCoeff_X _ _ (DT_one f)

/-! ### Part 2: The Taylor shift `shiftPoly` and the Miracle Identity -/

/-- Taylor shift of `P : Poly3 K` along `(x + fz u, y + fz T u, z - (fx + T fy) u)` in `((Poly3 K)[T])[u]`. -/
def shiftPoly (f P : Poly3 K) : ((Poly3 K)[X])[X] :=
  let lift : K →+* ((Poly3 K)[X])[X] :=
    (Polynomial.C.comp Polynomial.C).comp MvPolynomial.C
  let Xu : ((Poly3 K)[X])[X] :=
    Polynomial.C (Polynomial.C (MvPolynomial.X 0)) +
    Polynomial.C (Polynomial.C (fz f)) * Polynomial.X
  let Yu : ((Poly3 K)[X])[X] :=
    Polynomial.C (Polynomial.C (MvPolynomial.X 1)) +
    Polynomial.C (Polynomial.C (fz f) * Polynomial.X) * Polynomial.X
  let Zu : ((Poly3 K)[X])[X] :=
    Polynomial.C (Polynomial.C (MvPolynomial.X 2)) -
    Polynomial.C (Polynomial.C (fx f) + Polynomial.C (fy f) * Polynomial.X) * Polynomial.X
  MvPolynomial.eval₂ lift ![Xu, Yu, Zu] P

lemma shiftPoly_C (f : Poly3 K) (c : K) :
    shiftPoly f (MvPolynomial.C c) = Polynomial.C (Polynomial.C (MvPolynomial.C c)) := by
  simp [shiftPoly]

lemma shiftPoly_add (f P Q : Poly3 K) :
    shiftPoly f (P + Q) = shiftPoly f P + shiftPoly f Q := by
  simp [shiftPoly]

lemma shiftPoly_mul (f P Q : Poly3 K) :
    shiftPoly f (P * Q) = shiftPoly f P * shiftPoly f Q := by
  simp [shiftPoly]

lemma coeff_zero_shiftPoly (f P : Poly3 K) :
    (shiftPoly f P).coeff 0 = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftPoly_C]
  | add p q ihp ihq => rw [shiftPoly_add, Polynomial.coeff_add, ihp, ihq, map_add]
  | mul_X p i ih =>
    rw [shiftPoly_mul, Polynomial.mul_coeff_zero, ih]
    have hXi : (shiftPoly f (MvPolynomial.X i)).coeff 0 = Polynomial.C (MvPolynomial.X i) := by
      fin_cases i <;> simp [shiftPoly]
    rw [hXi, ← map_mul]

lemma shiftPoly_X0 (f : Poly3 K) :
    shiftPoly f (MvPolynomial.X 0) =
      Polynomial.C (Polynomial.C (MvPolynomial.X 0)) +
      Polynomial.C (Polynomial.C (fz f)) * Polynomial.X := by
  unfold shiftPoly; simp

lemma shiftPoly_X1 (f : Poly3 K) :
    shiftPoly f (MvPolynomial.X 1) =
      Polynomial.C (Polynomial.C (MvPolynomial.X 1)) +
      Polynomial.C (Polynomial.C (fz f) * Polynomial.X) * Polynomial.X := by
  unfold shiftPoly; simp

lemma shiftPoly_X2 (f : Poly3 K) :
    shiftPoly f (MvPolynomial.X 2) =
      Polynomial.C (Polynomial.C (MvPolynomial.X 2)) -
      Polynomial.C (Polynomial.C (fx f) + Polynomial.C (fy f) * Polynomial.X) * Polynomial.X := by
  unfold shiftPoly; simp

/-- The Miracle Identity: `C(C(fz)) * DTu(shiftPoly f P) - (C(C(fz)) + C(DT(C(fz))) * u) * ∂_u(shiftPoly f P) = u * C(Q2) * shiftPoly f (fz P)`. -/
theorem miracle_identity (f P : Poly3 K) :
    Polynomial.C (Polynomial.C (fz f)) * DTu f (shiftPoly f P) -
    (Polynomial.C (Polynomial.C (fz f)) + Polynomial.C (DT f (Polynomial.C (fz f))) * Polynomial.X) *
      Polynomial.derivative (shiftPoly f P) =
    Polynomial.X * Polynomial.C (Q2Poly f) * shiftPoly f (fz P) := by
  have hX0 :
      Polynomial.C (Polynomial.C (fz f)) * DTu f (shiftPoly f (MvPolynomial.X 0)) -
      (Polynomial.C (Polynomial.C (fz f)) + Polynomial.C (DT f (Polynomial.C (fz f))) * Polynomial.X) *
        Polynomial.derivative (shiftPoly f (MvPolynomial.X 0)) = 0 := by
    rw [shiftPoly_X0, DTu_add, DTu_C, DTu_mul, DTu_C, DTu_X]
    have hdx0 : DxPoly f (MvPolynomial.X 0 : Poly3 K) = fz f := by
      unfold DxPoly fx fz
      rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      ring
    have hdy0 : DyPoly f (MvPolynomial.X 0 : Poly3 K) = 0 := by
      unfold DyPoly fy fz
      rw [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      ring
    rw [DT_C, hdx0, hdy0]
    simp only [map_add, map_mul, Polynomial.derivative_C, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, map_zero, mul_zero, add_zero, zero_add, mul_one]
    ring
  have hX1 :
      Polynomial.C (Polynomial.C (fz f)) * DTu f (shiftPoly f (MvPolynomial.X 1)) -
      (Polynomial.C (Polynomial.C (fz f)) + Polynomial.C (DT f (Polynomial.C (fz f))) * Polynomial.X) *
        Polynomial.derivative (shiftPoly f (MvPolynomial.X 1)) = 0 := by
    rw [shiftPoly_X1, DTu_add, DTu_C, DTu_mul, DTu_C, DTu_X, DT_mul, DT_X]
    have hdx1 : DxPoly f (MvPolynomial.X 1 : Poly3 K) = 0 := by
      unfold DxPoly fx fz
      rw [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      ring
    have hdy1 : DyPoly f (MvPolynomial.X 1 : Poly3 K) = fz f := by
      unfold DyPoly fy fz
      rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      ring
    rw [DT_C, hdx1, hdy1]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, map_add, map_mul, map_zero, mul_zero, add_zero, zero_add, mul_one]
    ring
  have hX2 :
      Polynomial.C (Polynomial.C (fz f)) * DTu f (shiftPoly f (MvPolynomial.X 2)) -
      (Polynomial.C (Polynomial.C (fz f)) + Polynomial.C (DT f (Polynomial.C (fz f))) * Polynomial.X) *
        Polynomial.derivative (shiftPoly f (MvPolynomial.X 2)) =
      Polynomial.X * Polynomial.C (Q2Poly f) := by
    rw [shiftPoly_X2, DTu_sub, DTu_C, DTu_mul, DTu_C, DTu_X, DT_add, DT_mul, DT_X]
    have hdx2 : DxPoly f (MvPolynomial.X 2 : Poly3 K) = -fx f := by
      unfold DxPoly fx fz
      rw [MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), MvPolynomial.pderiv_X_self]
      ring
    have hdy2 : DyPoly f (MvPolynomial.X 2 : Poly3 K) = -fy f := by
      unfold DyPoly fy fz
      rw [MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), MvPolynomial.pderiv_X_self]
      ring
    rw [DT_C, hdx2, hdy2]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, map_sub, map_add, map_mul, map_neg, mul_zero, add_zero, zero_add,
      mul_one]
    have hQ2_id :
        -(Polynomial.C (fz f) * (DT f (Polynomial.C (fx f)) + DT f (Polynomial.C (fy f)) * Polynomial.X)) +
        DT f (Polynomial.C (fz f)) * (Polynomial.C (fx f) + Polynomial.C (fy f) * Polynomial.X) =
        Q2Poly f := by
      rw [DT_C, DT_C, DT_C]
      unfold Q2Poly
      have hS1 : S0 f = -(fz f * DyPoly f (fx f) - fx f * DyPoly f (fz f)) := rfl
      have hS2 := S0_eq_Dx_fy f
      have hR : R0 f = -(fz f * DxPoly f (fx f) - fx f * DxPoly f (fz f)) := rfl
      have hT : T0 f = -(fz f * DyPoly f (fy f) - fy f * DyPoly f (fz f)) := rfl
      have hR_C := congrArg Polynomial.C hR
      have hS1_C := congrArg Polynomial.C hS1
      have hS2_C := congrArg Polynomial.C hS2
      have hT_C := congrArg Polynomial.C hT
      simp only [map_neg, map_sub, map_mul] at hR_C hS1_C hS2_C hT_C
      linear_combination -hR_C - hS1_C * Polynomial.X - hS2_C * Polynomial.X - hT_C * Polynomial.X ^ 2
    have hQ2_CC := congrArg Polynomial.C hQ2_id
    simp only [map_add, map_neg, map_mul] at hQ2_CC
    linear_combination Polynomial.X * hQ2_CC
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfz0 : fz (MvPolynomial.C c : Poly3 K) = 0 := by unfold fz; simp
    have hshift0 : shiftPoly f (0 : Poly3 K) = 0 := by simp [shiftPoly]
    have hDTc : DT f (Polynomial.C (MvPolynomial.C c)) = 0 := by
      rw [DT_C]; unfold DxPoly DyPoly fx fy fz; simp
    rw [shiftPoly_C, DTu_C, hDTc, Polynomial.derivative_C, hfz0, hshift0]
    simp only [map_zero, mul_zero, sub_self]
  | add p q ihp ihq =>
    have hfz_add : fz (p + q) = fz p + fz q := by unfold fz; exact map_add _ p q
    rw [shiftPoly_add, DTu_add, map_add, hfz_add, shiftPoly_add]
    linear_combination ihp + ihq
  | mul_X p i ih =>
    have hfz_mul : fz (p * MvPolynomial.X i) = p * fz (MvPolynomial.X i) + MvPolynomial.X i * fz p := by
      unfold fz; rw [MvPolynomial.pderiv_mul]; ring
    rw [shiftPoly_mul, DTu_mul, Polynomial.derivative_mul, hfz_mul, shiftPoly_add,
      shiftPoly_mul, shiftPoly_mul]
    fin_cases i
    · have hfz0 : fz (MvPolynomial.X (0 : Fin 3) : Poly3 K) = 0 := by
        unfold fz; exact MvPolynomial.pderiv_X_of_ne (by decide)
      have hsh0 : shiftPoly f (0 : Poly3 K) = 0 := by simp [shiftPoly]
      have h0 : (⟨0, by omega⟩ : Fin 3) = (0 : Fin 3) := rfl
      rw [h0, hfz0, hsh0]
      linear_combination shiftPoly f (MvPolynomial.X 0) * ih + shiftPoly f p * hX0
    · have hfz1 : fz (MvPolynomial.X (1 : Fin 3) : Poly3 K) = 0 := by
        unfold fz; exact MvPolynomial.pderiv_X_of_ne (by decide)
      have hsh0 : shiftPoly f (0 : Poly3 K) = 0 := by simp [shiftPoly]
      have h1 : (⟨1, by omega⟩ : Fin 3) = (1 : Fin 3) := rfl
      rw [h1, hfz1, hsh0]
      linear_combination shiftPoly f (MvPolynomial.X 1) * ih + shiftPoly f p * hX1
    · have hfz2 : fz (MvPolynomial.X (2 : Fin 3) : Poly3 K) = 1 := by
        unfold fz; exact MvPolynomial.pderiv_X_self 2
      have hsh1 : shiftPoly f (1 : Poly3 K) = 1 := by simp [shiftPoly]
      have h2 : (⟨2, by omega⟩ : Fin 3) = (2 : Fin 3) := rfl
      rw [h2, hfz2, hsh1]
      linear_combination shiftPoly f (MvPolynomial.X 2) * ih + shiftPoly f p * hX2

/-- Coefficient recurrence extracted from `miracle_identity f f`. -/
lemma coeff_shiftPoly_recurrence (f : Poly3 K) (k : ℕ) :
    ((k + 1 : ℕ) : (Poly3 K)[X]) * Polynomial.C (fz f) * (shiftPoly f f).coeff (k + 1) =
    Polynomial.C (fz f) * DT f ((shiftPoly f f).coeff k) -
    (k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f)) * (shiftPoly f f).coeff k -
    Q2Poly f * (if k = 0 then 0 else (shiftPoly f (fz f)).coeff (k - 1)) := by
  have h := congrArg (fun G => G.coeff k) (miracle_identity f f)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_mapCoeff, DTu] at h
  have h1 : (Polynomial.C (DT f (Polynomial.C (fz f))) * Polynomial.X *
      Polynomial.derivative (shiftPoly f f)).coeff k =
      DT f (Polynomial.C (fz f)) * (k : (Poly3 K)[X]) * (shiftPoly f f).coeff k := by
    rw [mul_assoc, Polynomial.coeff_C_mul, coeff_X_mul_eq]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_derivative]
      push_cast; ring
  have h2 : (Polynomial.X * Polynomial.C (Q2Poly f) * shiftPoly f (fz f)).coeff k =
      Q2Poly f * (if k = 0 then 0 else (shiftPoly f (fz f)).coeff (k - 1)) := by
    rw [mul_comm Polynomial.X (Polynomial.C (Q2Poly f)), mul_assoc, Polynomial.coeff_C_mul,
      coeff_X_mul_eq]
  have h3 : ((Polynomial.C (Polynomial.C (fz f)) +
      Polynomial.C (DT f (Polynomial.C (fz f))) * Polynomial.X) *
      Polynomial.derivative (shiftPoly f f)).coeff k =
      Polynomial.C (fz f) * ((shiftPoly f f).coeff (k + 1) * ((k + 1 : ℕ) : (Poly3 K)[X])) +
      DT f (Polynomial.C (fz f)) * (k : (Poly3 K)[X]) * (shiftPoly f f).coeff k := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, h1]
    push_cast; ring
  rw [h3, h2] at h
  linear_combination -h

/-- Degree bound: `(shiftPoly f P).natDegree ≤ P.totalDegree`. -/
lemma natDegree_shiftPoly_le (f P : Poly3 K) : (shiftPoly f P).natDegree ≤ P.totalDegree := by
  unfold shiftPoly
  set v : Fin 3 → ((Poly3 K)[X])[X] :=
    ![Polynomial.C (Polynomial.C (MvPolynomial.X 0)) + Polynomial.C (Polynomial.C (fz f)) * Polynomial.X,
      Polynomial.C (Polynomial.C (MvPolynomial.X 1)) + Polynomial.C (Polynomial.C (fz f) * Polynomial.X) * Polynomial.X,
      Polynomial.C (Polynomial.C (MvPolynomial.X 2)) - Polynomial.C (Polynomial.C (fx f) + Polynomial.C (fy f) * Polynomial.X) * Polynomial.X]
  change (MvPolynomial.eval₂ ((Polynomial.C.comp Polynomial.C).comp MvPolynomial.C) v P).natDegree ≤ P.totalDegree
  rw [MvPolynomial.eval₂_eq']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  dsimp only [Function.comp_apply]
  have hv1 : ∀ i : Fin 3, (v i).natDegree ≤ 1 := by
    intro i
    have hmul_X : ∀ c : (Poly3 K)[X], (Polynomial.C c * Polynomial.X).natDegree ≤ 1 := fun c =>
      (Polynomial.natDegree_mul_le).trans (by simp)
    fin_cases i
    · change (Polynomial.C (Polynomial.C (MvPolynomial.X 0)) + Polynomial.C (Polynomial.C (fz f)) * Polynomial.X).natDegree ≤ 1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (hmul_X _))
    · change (Polynomial.C (Polynomial.C (MvPolynomial.X 1)) + Polynomial.C (Polynomial.C (fz f) * Polynomial.X) * Polynomial.X).natDegree ≤ 1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (hmul_X _))
    · change (Polynomial.C (Polynomial.C (MvPolynomial.X 2)) - Polynomial.C (Polynomial.C (fx f) + Polynomial.C (fy f) * Polynomial.X) * Polynomial.X).natDegree ≤ 1
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hmul_X _))
  have hprod : (∏ i : Fin 3, (v i) ^ (s i)).natDegree ≤ ∑ i : Fin 3, s i := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    calc s i * (v i).natDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hv1 i)
      _ = s i := mul_one _
  have hsum_eq : (∑ i : Fin 3, s i) = s.sum (fun _ e => e) :=
    (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
  calc
    (((Polynomial.C.comp Polynomial.C).comp MvPolynomial.C) (P.coeff s) *
        ∏ i : Fin 3, (v i) ^ (s i)).natDegree
        ≤ (((Polynomial.C.comp Polynomial.C).comp MvPolynomial.C) (P.coeff s)).natDegree +
          (∏ i : Fin 3, (v i) ^ (s i)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i : Fin 3, s i := by
          rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.natDegree_C]
          exact Nat.add_le_add_left hprod 0
    _ = s.sum (fun _ e => e) := by rw [zero_add, hsum_eq]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

/-- Ring homomorphism evaluating `(Poly3 K)[T]` at `p : Pt3 K` and `m : K`. -/
def evalRT (p : Pt3 K) (m : K) : (Poly3 K)[X] →+* K :=
  (Polynomial.evalRingHom m).comp (Polynomial.mapRingHom (MvPolynomial.eval ![p.1, p.2.1, p.2.2]))

lemma evalRT_C (p : Pt3 K) (m : K) (P : Poly3 K) :
    evalRT p m (Polynomial.C P) = eval3 P p := by
  simp [evalRT, eval3]

lemma evalRT_X (p : Pt3 K) (m : K) : evalRT p m Polynomial.X = m := by
  simp [evalRT]

lemma evalRT_Q2Poly (f : Poly3 K) (p : Pt3 K) (m : K) :
    evalRT p m (Q2Poly f) = eval3 (R0 f) p + 2 * eval3 (S0 f) p * m + eval3 (T0 f) p * m ^ 2 := by
  unfold Q2Poly
  simp only [map_add, map_mul, map_pow, map_ofNat, evalRT_C, evalRT_X]

private lemma eval3_X0 (q : Pt3 K) : eval3 (MvPolynomial.X 0 : Poly3 K) q = q.1 := by
  unfold eval3; simp

private lemma eval3_X1 (q : Pt3 K) : eval3 (MvPolynomial.X 1 : Poly3 K) q = q.2.1 := by
  unfold eval3; simp

private lemma eval3_X2 (q : Pt3 K) : eval3 (MvPolynomial.X 2 : Poly3 K) q = q.2.2 := by
  unfold eval3; simp

/-- Evaluating `shiftPoly f P` at `(p, m)` in the coefficients and `u` in the outer variable gives
`eval3 P (p.1 + fz(p) u, p.2.1 + fz(p) m u, p.2.2 - (fx(p) + m fy(p)) u)`. -/
lemma eval_shiftPoly (f P : Poly3 K) (p : Pt3 K) (m u : K) :
    ((shiftPoly f P).map (evalRT p m)).eval u =
      eval3 P (p.1 + eval3 (fz f) p * u, p.2.1 + eval3 (fz f) p * m * u,
        p.2.2 - (eval3 (fx f) p + eval3 (fy f) p * m) * u) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftPoly_C, evalRT_C, eval3_C]
  | add a b iha ihb =>
    simp only [shiftPoly_add, Polynomial.map_add, Polynomial.eval_add, eval3_add, iha, ihb]
  | mul_X a i iha =>
    have hXi : ((shiftPoly f (MvPolynomial.X i)).map (evalRT p m)).eval u =
        eval3 (MvPolynomial.X i) (p.1 + eval3 (fz f) p * u, p.2.1 + eval3 (fz f) p * m * u,
          p.2.2 - (eval3 (fx f) p + eval3 (fy f) p * m) * u) := by
      fin_cases i
      · have h0 : (⟨0, by omega⟩ : Fin 3) = (0 : Fin 3) := rfl
        rw [h0, shiftPoly_X0, eval3_X0]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          evalRT_C, eval3_X0]
      · have h1 : (⟨1, by omega⟩ : Fin 3) = (1 : Fin 3) := rfl
        rw [h1, shiftPoly_X1, eval3_X1]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          map_mul, evalRT_C, evalRT_X, eval3_X1]
      · have h2 : (⟨2, by omega⟩ : Fin 3) = (2 : Fin 3) := rfl
        rw [h2, shiftPoly_X2, eval3_X2]
        simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          map_add, map_mul, evalRT_C, evalRT_X, eval3_X2]
    rw [shiftPoly_mul, Polynomial.map_mul, Polynomial.eval_mul, eval3_mul, iha, hXi]

/-! ### Part 3: Helper lemmas for linear polynomials & `not_all_second_form_zero` -/

/-- Over an infinite field `K`, `totalDegree (a * b) = totalDegree a + totalDegree b` for nonzero `a, b : Poly3 K`. -/
lemma totalDegree_mul_eq [Infinite K] {a b : Poly3 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).totalDegree = a.totalDegree + b.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul a b)
  -- Take top homogeneous parts of a and b; pick a point c where both are nonzero, then restrict to t ↦ t*c!
  let da := a.totalDegree
  let db := b.totalDegree
  let atop : Poly3 K := ∑ s ∈ a.support.filter (fun s => s.sum (fun _ e => e) = da),
    MvPolynomial.monomial s (a.coeff s)
  let btop : Poly3 K := ∑ s ∈ b.support.filter (fun s => s.sum (fun _ e => e) = db),
    MvPolynomial.monomial s (b.coeff s)
  have hatop_ne : atop ≠ 0 := by
    have hex : ∃ s ∈ a.support, s.sum (fun _ e => e) = da := by
      have hne : a.support.Nonempty := MvPolynomial.support_nonempty.mpr ha
      obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup a.support hne (fun s => s.sum (fun _ e => e))
      exact ⟨s, hs, hmax.symm⟩
    obtain ⟨s0, hs0, hsum0⟩ := hex
    intro h0
    have hc := congrArg (fun P : Poly3 K => P.coeff s0) h0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single s0] at hc
    · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
      exact (MvPolynomial.mem_support_iff.mp hs0) hc
    · intro s _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs0, hsum0⟩) hnot
  have hbtop_ne : btop ≠ 0 := by
    have hex : ∃ s ∈ b.support, s.sum (fun _ e => e) = db := by
      have hne : b.support.Nonempty := MvPolynomial.support_nonempty.mpr hb
      obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup b.support hne (fun s => s.sum (fun _ e => e))
      exact ⟨s, hs, hmax.symm⟩
    obtain ⟨s0, hs0, hsum0⟩ := hex
    intro h0
    have hc := congrArg (fun P : Poly3 K => P.coeff s0) h0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single s0] at hc
    · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
      exact (MvPolynomial.mem_support_iff.mp hs0) hc
    · intro s _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs0, hsum0⟩) hnot
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_mv (mul_ne_zero hatop_ne hbtop_ne)
  rw [map_mul] at hc
  have hca : MvPolynomial.eval c atop ≠ 0 := fun h => hc (by simp [h])
  have hcb : MvPolynomial.eval c btop ≠ 0 := fun h => hc (by simp [h])
  -- Define φ : Poly3 K →ₐ[K] K[X] sending X i ↦ C (c i) * X
  let φ : Poly3 K →ₐ[K] K[X] := MvPolynomial.aeval (fun i => Polynomial.C (c i) * Polynomial.X)
  have hφ_mon : ∀ (s : Fin 3 →₀ ℕ) (r : K),
      φ (MvPolynomial.monomial s r) =
        Polynomial.C (r * s.prod (fun i e => (c i) ^ e)) * Polynomial.X ^ (s.sum fun _ e => e) := by
    intro s r
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    have hprod : φ (s.prod fun i e => MvPolynomial.X i ^ e) =
        Polynomial.C (s.prod fun i e => (c i) ^ e) * Polynomial.X ^ (s.sum fun _ e => e) := by
      unfold Finsupp.prod Finsupp.sum
      rw [map_prod]
      have hterm : ∀ i ∈ s.support,
          φ (MvPolynomial.X i ^ (s i)) = Polynomial.C ((c i) ^ (s i)) * Polynomial.X ^ (s i) := by
        intro i _; simp [φ, mul_pow, map_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← mul_assoc, ← map_mul]
  have hφ_coeff : ∀ (P : Poly3 K) (d : ℕ),
      (φ P).coeff d =
        MvPolynomial.eval c (∑ s ∈ P.support.filter (fun s => s.sum (fun _ e => e) = d),
          MvPolynomial.monomial s (P.coeff s)) := by
    intro P d
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    have hsc : ∀ (t : Finset (Fin 3 →₀ ℕ)) (F : (Fin 3 →₀ ℕ) → K[X]),
        (∑ s ∈ t, F s).coeff d = ∑ s ∈ t, (F s).coeff d := fun t F => by simp
    rw [hsc]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hφ_mon, Polynomial.coeff_C_mul_X_pow]
    by_cases h : (s.sum fun _ e => e) = d
    · simp [h, MvPolynomial.eval_monomial]
    · simp [h, Ne.symm h]
  have hφ_le : ∀ P : Poly3 K, (φ P).natDegree ≤ P.totalDegree := by
    intro P
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hφ_coeff]
    have hempty : P.support.filter (fun s => s.sum (fun _ e => e) = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs hsum
      have := MvPolynomial.le_totalDegree hs
      omega
    rw [hempty, Finset.sum_empty, map_zero]
  have hφa_deg : (φ a).natDegree = da :=
    le_antisymm (hφ_le a) (Polynomial.le_natDegree_of_ne_zero (by rw [hφ_coeff]; exact hca))
  have hφb_deg : (φ b).natDegree = db :=
    le_antisymm (hφ_le b) (Polynomial.le_natDegree_of_ne_zero (by rw [hφ_coeff]; exact hcb))
  have hφa_ne : φ a ≠ 0 := fun h => hca (by rw [← hφ_coeff, h, Polynomial.coeff_zero])
  have hφb_ne : φ b ≠ 0 := fun h => hcb (by rw [← hφ_coeff, h, Polynomial.coeff_zero])
  calc da + db = (φ a).natDegree + (φ b).natDegree := by rw [hφa_deg, hφb_deg]
    _ = (φ a * φ b).natDegree := (Polynomial.natDegree_mul hφa_ne hφb_ne).symm
    _ = (φ (a * b)).natDegree := by rw [map_mul]
    _ ≤ (a * b).totalDegree := hφ_le (a * b)

/-- Over an infinite field `K`, a polynomial in `Poly3 K` is a unit iff it is a nonzero constant. -/
lemma isUnit_poly3_iff [Infinite K] {P : Poly3 K} :
    IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 := by
  constructor
  · intro hu
    refine ⟨hu.ne_zero, ?_⟩
    obtain ⟨Q, hQ⟩ := isUnit_iff_exists_inv.mp hu
    have hQ0 : Q ≠ 0 := fun h => by rw [h, mul_zero] at hQ; exact zero_ne_one hQ
    have hsum := totalDegree_mul_eq hu.ne_zero hQ0
    rw [hQ, MvPolynomial.totalDegree_one] at hsum
    omega
  · rintro ⟨hP0, hdeg0⟩
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    rw [hdeg0]
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP0 (by rw [hdeg0, h, map_zero])
    exact RingHom.isUnit_map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc0)

/-- Any polynomial in `Poly3 K` of total degree `1` is irreducible. -/
lemma irreducible_of_totalDegree_eq_one [Infinite K] (H : Poly3 K) (hdeg : H.totalDegree = 1) :
    Irreducible H := by
  have hH0 : H ≠ 0 := by intro h; rw [h, MvPolynomial.totalDegree_zero] at hdeg; omega
  have hnotu : ¬ IsUnit H := fun hu => by have := (isUnit_poly3_iff.mp hu).2; omega
  refine ⟨hnotu, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h => hH0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hH0 (by rw [hab, h, mul_zero])
  have hsum := totalDegree_mul_eq ha0 hb0
  rw [← hab, hdeg] at hsum
  rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
  · left; exact isUnit_poly3_iff.mpr ⟨ha0, ha⟩
  · right; exact isUnit_poly3_iff.mpr ⟨hb0, hb⟩

/-- A polynomial of degree `> deg g` cannot divide a nonzero polynomial `g`. -/
lemma not_dvd_of_totalDegree_lt [Infinite K] {f g : Poly3 K} (hg : g ≠ 0)
    (hlt : g.totalDegree < f.totalDegree) :
    ¬ f ∣ g := by
  rintro ⟨q, rfl⟩
  have hf0 : f ≠ 0 := fun h => hg (by rw [h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hg (by rw [h, mul_zero])
  have hsum := totalDegree_mul_eq hf0 hq0
  omega

/-- Over an algebraically closed field of char `p` (`2 ≤ deg f < p`), an irreducible surface
with `¬ f ∣ fz f` cannot have `f ∣ R0 f`, `f ∣ S0 f`, and `f ∣ T0 f` simultaneously. -/
theorem not_all_second_form_zero [IsAlgClosed K] {p : ℕ} [CharP K p]
    (f : Poly3 K) (hf : Irreducible f) (hdeg2 : 2 ≤ f.totalDegree) (hdegp : f.totalDegree < p)
    (hfz : ¬ f ∣ fz f) :
    ¬ (f ∣ R0 f ∧ f ∣ S0 f ∧ f ∣ T0 f) := by
  rintro ⟨hR, hS, hT⟩
  -- Ideal I = (C f) in (Poly3 K)[T] contains Q2Poly f and is DT-invariant!
  let I : Ideal (Poly3 K)[X] := Ideal.span {Polynomial.C f}
  have hQ2_mem : Q2Poly f ∈ I := by
    obtain ⟨r, hr⟩ := hR; obtain ⟨s, hs⟩ := hS; obtain ⟨t, ht⟩ := hT
    have hq : Q2Poly f = Polynomial.C f *
        (Polynomial.C r + 2 * Polynomial.C s * Polynomial.X + Polynomial.C t * Polynomial.X ^ 2) := by
      unfold Q2Poly; rw [hr, hs, ht]; simp only [map_mul]; ring
    rw [hq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hDT_mem : ∀ H ∈ I, DT f H ∈ I := by
    intro H hH
    rw [Ideal.mem_span_singleton] at hH ⊢
    obtain ⟨U, rfl⟩ := hH
    rw [DT_mul, DT_C_self, mul_zero, add_zero]
    exact ⟨DT f U, rfl⟩
  -- Prove by induction on k ≤ f.totalDegree: C(fz)^k * (shiftPoly f f).coeff k ∈ I
  have hcoeff_mem : ∀ k ≤ f.totalDegree,
      Polynomial.C (fz f) ^ k * (shiftPoly f f).coeff k ∈ I := by
    intro k hk
    induction k with
    | zero =>
      rw [pow_zero, one_mul, coeff_zero_shiftPoly]
      exact Ideal.subset_span (Set.mem_singleton _)
    | succ k ih =>
      have hk_le : k ≤ f.totalDegree := by omega
      have hprev := ih hk_le
      have hDT_prev := hDT_mem _ hprev
      have hDT_exp : DT f (Polynomial.C (fz f) ^ k * (shiftPoly f f).coeff k) =
          Polynomial.C (fz f) ^ k * DT f ((shiftPoly f f).coeff k) +
          (k : (Poly3 K)[X]) * Polynomial.C (fz f) ^ (k - 1) * DT f (Polynomial.C (fz f)) *
            (shiftPoly f f).coeff k := by
        rw [DT_mul, DT_pow]; ring
      have hDT_Fk : Polynomial.C (fz f) ^ (k + 1) * DT f ((shiftPoly f f).coeff k) ∈ I := by
        have h1 : Polynomial.C (fz f) * DT f (Polynomial.C (fz f) ^ k * (shiftPoly f f).coeff k) ∈ I :=
          Ideal.mul_mem_left I _ hDT_prev
        have h2 : (k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f)) *
            (Polynomial.C (fz f) ^ k * (shiftPoly f f).coeff k) ∈ I :=
          Ideal.mul_mem_left I _ hprev
        have heq : Polynomial.C (fz f) ^ (k + 1) * DT f ((shiftPoly f f).coeff k) =
            Polynomial.C (fz f) * DT f (Polynomial.C (fz f) ^ k * (shiftPoly f f).coeff k) -
            (k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f)) *
              (Polynomial.C (fz f) ^ k * (shiftPoly f f).coeff k) := by
          rw [hDT_exp]
          cases k with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            rw [pow_succ (Polynomial.C (fz f)) m, pow_succ (Polynomial.C (fz f)) (m + 1)]
            ring
        rw [heq]
        exact Ideal.sub_mem I h1 h2
      have hrec := coeff_shiftPoly_recurrence f k
      have hscaled : ((k + 1 : ℕ) : (Poly3 K)[X]) *
          (Polynomial.C (fz f) ^ (k + 1) * (shiftPoly f f).coeff (k + 1)) ∈ I := by
        have heq : ((k + 1 : ℕ) : (Poly3 K)[X]) *
            (Polynomial.C (fz f) ^ (k + 1) * (shiftPoly f f).coeff (k + 1)) =
            Polynomial.C (fz f) ^ k *
              (((k + 1 : ℕ) : (Poly3 K)[X]) * Polynomial.C (fz f) * (shiftPoly f f).coeff (k + 1)) := by
          rw [pow_succ]; ring
        rw [heq, hrec]
        have hterm1 : Polynomial.C (fz f) ^ (k + 1) * DT f ((shiftPoly f f).coeff k) ∈ I := hDT_Fk
        have hterm2 : (k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f)) *
            (Polynomial.C (fz f) ^ k * (shiftPoly f f).coeff k) ∈ I := Ideal.mul_mem_left I _ hprev
        have hterm3 : Polynomial.C (fz f) ^ k *
            (Q2Poly f * (if k = 0 then 0 else (shiftPoly f (fz f)).coeff (k - 1))) ∈ I := by
          rw [mul_comm (Q2Poly f), ← mul_assoc]
          exact Ideal.mul_mem_left I _ hQ2_mem
        have hcomb : Polynomial.C (fz f) ^ k *
            (Polynomial.C (fz f) * DT f ((shiftPoly f f).coeff k) -
             (k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f)) * (shiftPoly f f).coeff k -
             Q2Poly f * (if k = 0 then 0 else (shiftPoly f (fz f)).coeff (k - 1))) =
            Polynomial.C (fz f) ^ (k + 1) * DT f ((shiftPoly f f).coeff k) -
            (k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f)) *
              (Polynomial.C (fz f) ^ k * (shiftPoly f f).coeff k) -
            Polynomial.C (fz f) ^ k *
              (Q2Poly f * (if k = 0 then 0 else (shiftPoly f (fz f)).coeff (k - 1))) := by
          rw [pow_succ]; ring
        rw [hcomb]
        exact Ideal.sub_mem I (Ideal.sub_mem I hterm1 hterm2) hterm3
      -- Divide by (k + 1 : K) ≠ 0 since k + 1 ≤ f.totalDegree < p
      have hk1_ne : ((k + 1 : ℕ) : K) ≠ 0 := by
        intro h0
        have hdvd := (CharP.cast_eq_zero_iff K p (k + 1)).mp h0
        have hp_le := Nat.le_of_dvd (Nat.succ_pos k) hdvd
        omega
      have hinv : Polynomial.C (MvPolynomial.C ((k + 1 : ℕ) : K)⁻¹) *
          (((k + 1 : ℕ) : (Poly3 K)[X]) *
            (Polynomial.C (fz f) ^ (k + 1) * (shiftPoly f f).coeff (k + 1))) =
          Polynomial.C (fz f) ^ (k + 1) * (shiftPoly f f).coeff (k + 1) := by
        have hcast : ((k + 1 : ℕ) : (Poly3 K)[X]) = Polynomial.C (MvPolynomial.C ((k + 1 : ℕ) : K)) := by
          simp
        rw [hcast, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hk1_ne, map_one, map_one, one_mul]
      rw [← hinv]
      exact Ideal.mul_mem_left I _ hscaled
  -- Pick a point p0 ∈ V(f) with eval3 (fz f) p0 ≠ 0 using contrapositive of dvd_of_vanish_open
  have hex_p0 : ∃ p0 : Pt3 K, eval3 f p0 = 0 ∧ eval3 (fz f) p0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hfz
    exact dvd_of_vanish_open (W := (1 : Poly3 K)) hf
      (by intro h; exact hf.not_isUnit (isUnit_of_dvd_one h))
      (fun q hfq _ => hall q hfq)
  obtain ⟨p0, hfp0, hfz_p0⟩ := hex_p0
  -- For EVERY m, u : K, the shifted point lies in V(f)!
  have hshift_zero : ∀ m u : K,
      eval3 f (p0.1 + eval3 (fz f) p0 * u, p0.2.1 + eval3 (fz f) p0 * m * u,
        p0.2.2 - (eval3 (fx f) p0 + eval3 (fy f) p0 * m) * u) = 0 := by
    intro m u
    rw [← eval_shiftPoly f f p0 m u]
    have hmap0 : (shiftPoly f f).map (evalRT p0 m) = 0 := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hk : k ≤ f.totalDegree
      · have hmem := hcoeff_mem k hk
        rw [Ideal.mem_span_singleton] at hmem
        obtain ⟨U, hU⟩ := hmem
        have hev := congrArg (evalRT p0 m) hU
        rw [map_mul, map_pow, evalRT_C, map_mul, evalRT_C, hfp0, zero_mul] at hev
        exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero k hfz_p0)
      · have hgt : (shiftPoly f f).natDegree < k :=
          lt_of_le_of_lt (natDegree_shiftPoly_le f f) (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    rw [hmap0, Polynomial.eval_zero]
  -- Define tangent plane H at p0
  let H : Poly3 K :=
    MvPolynomial.C (eval3 (fx f) p0) * (MvPolynomial.X 0 - MvPolynomial.C p0.1) +
    MvPolynomial.C (eval3 (fy f) p0) * (MvPolynomial.X 1 - MvPolynomial.C p0.2.1) +
    MvPolynomial.C (eval3 (fz f) p0) * (MvPolynomial.X 2 - MvPolynomial.C p0.2.2)
  have hH_eval : ∀ q : Pt3 K, eval3 H q =
      eval3 (fx f) p0 * (q.1 - p0.1) + eval3 (fy f) p0 * (q.2.1 - p0.2.1) +
      eval3 (fz f) p0 * (q.2.2 - p0.2.2) := by
    intro q; simp [H, eval3_add, eval3_sub, eval3_mul, eval3_C, eval3]
  have hH_deg : H.totalDegree = 1 := by
    apply le_antisymm
    · unfold H
      have hlin : ∀ (a c : K) (i : Fin 3),
          (MvPolynomial.C a * (MvPolynomial.X i - MvPolynomial.C c) : Poly3 K).totalDegree ≤ 1 := by
        intro a c i
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X i).le ?_)
        rw [← map_neg MvPolynomial.C, MvPolynomial.totalDegree_C]; omega
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hlin _ _ 2))
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hlin _ _ 0) (hlin _ _ 1))
    · by_contra hlt
      have h0 : H.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
      have hv1 := hH_eval (p0.1, p0.2.1, p0.2.2)
      have hv2 := hH_eval (p0.1, p0.2.1, p0.2.2 + 1)
      rw [h0, eval3_C] at hv1 hv2
      have hdiff : eval3 (fz f) p0 = 0 := by linear_combination hv1 - hv2
      exact hfz_p0 hdiff
  have hH_irr : Irreducible H := irreducible_of_totalDegree_eq_one H hH_deg
  have hH_not_dvd : ¬ H ∣ (MvPolynomial.X 0 - MvPolynomial.C p0.1) := by
    rintro ⟨Q, hQ⟩
    have hv := congrArg (fun P => eval3 P (p0.1, p0.2.1, p0.2.2 + 1)) hQ
    have hx0_val : eval3 (MvPolynomial.X 0 - MvPolynomial.C p0.1 : Poly3 K) (p0.1, p0.2.1, p0.2.2 + 1) = 0 := by
      simp [eval3_sub, eval3_C, eval3]
    rw [hx0_val, eval3_mul, hH_eval] at hv
    simp only [sub_self, mul_zero, zero_add, add_sub_cancel_left, mul_one] at hv
    have hQ0 : eval3 Q (p0.1, p0.2.1, p0.2.2 + 1) = 0 := (mul_eq_zero.mp hv.symm).resolve_left hfz_p0
    have hX0_ne : (MvPolynomial.X 0 - MvPolynomial.C p0.1 : Poly3 K) ≠ 0 := by
      intro h0
      have := congrArg (fun P => eval3 P (p0.1 + 1, 0, 0)) h0
      simp [eval3_sub, eval3_C, eval3] at this
    have hQ_ne : Q ≠ 0 := fun h0 => hX0_ne (by rw [hQ, h0, mul_zero])
    have hX0_deg : (MvPolynomial.X 0 - MvPolynomial.C p0.1 : Poly3 K).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X 0).le ?_)
      rw [← map_neg MvPolynomial.C, MvPolynomial.totalDegree_C]; omega
    have hsum := totalDegree_mul_eq hH_irr.ne_zero hQ_ne
    rw [← hQ, hH_deg] at hsum
    have hQ_deg0 : Q.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hQ_deg0
    rw [hQ_deg0, eval3_C] at hQ0
    exact hQ_ne (by rw [hQ_deg0, hQ0, map_zero])
  have hH_dvd_f : H ∣ f := by
    apply dvd_of_vanish_open (W := (MvPolynomial.X 0 - MvPolynomial.C p0.1 : Poly3 K)) hH_irr hH_not_dvd
    intro q hHq hxq
    rw [hH_eval] at hHq
    have hdx : q.1 - p0.1 ≠ 0 := by simpa [eval3_sub, eval3_C, eval3] using hxq
    let u := (q.1 - p0.1) / eval3 (fz f) p0
    let m := (q.2.1 - p0.2.1) / (q.1 - p0.1)
    have hq_eq : q = (p0.1 + eval3 (fz f) p0 * u, p0.2.1 + eval3 (fz f) p0 * m * u,
        p0.2.2 - (eval3 (fx f) p0 + eval3 (fy f) p0 * m) * u) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp [u]; field_simp [hfz_p0]; ring
      · dsimp [u, m]; field_simp [hfz_p0, hdx]; ring
      · dsimp [u, m]; field_simp [hfz_p0, hdx]
        linear_combination hHq
    rw [hq_eq]
    exact hshift_zero m u
  obtain ⟨Q, hQ⟩ := hH_dvd_f
  rcases hf.isUnit_or_isUnit hQ with hHu | hQu
  · exact hH_irr.not_isUnit hHu
  · have hQ_deg0 : Q.totalDegree = 0 := (isUnit_poly3_iff.mp hQu).2
    have hsum := totalDegree_mul_eq hH_irr.ne_zero hQu.ne_zero
    rw [← hQ, hH_deg, hQ_deg0] at hsum
    omega

/-! ### Part 4: Lines through generic points under `f ∣ L1Poly f ∧ f ∣ L0Poly f` -/

/-- Under `f ∣ L1Poly f` and `f ∣ L0Poly f`, the ideal `(C f, Q2Poly f)` satisfies
`C(fz * T0^2) * DT(H) ∈ I` for every `H ∈ I`, so `C(fz * T0)^(4k) * F_k ∈ I` for all `k ≤ deg f < p`. -/
lemma coeff_shiftPoly_mem_ideal_of_L1_L0 {p : ℕ} [CharP K p]
    (f : Poly3 K) (hdegp : f.totalDegree < p)
    (hL1 : f ∣ L1Poly f) (hL0 : f ∣ L0Poly f) :
    ∀ k ≤ f.totalDegree,
      Polynomial.C (fz f * T0 f) ^ (4 * k) * (shiftPoly f f).coeff k ∈
        Ideal.span ({Polynomial.C f, Q2Poly f} : Set (Poly3 K)[X]) := by
  let I : Ideal (Poly3 K)[X] := Ideal.span ({Polynomial.C f, Q2Poly f} : Set (Poly3 K)[X])
  have hf_mem : Polynomial.C f ∈ I := Ideal.subset_span (by simp)
  have hQ2_mem : Q2Poly f ∈ I := Ideal.subset_span (by simp)
  have hDT_Q2_mem : Polynomial.C (fz f * T0 f ^ 2) * DT f (Q2Poly f) ∈ I := by
    obtain ⟨u1, hu1⟩ := hL1; obtain ⟨u0, hu0⟩ := hL0
    have hrem : Polynomial.C (L1Poly f) * Polynomial.X + Polynomial.C (L0Poly f) ∈ I := by
      have heq : Polynomial.C (L1Poly f) * Polynomial.X + Polynomial.C (L0Poly f) =
          (Polynomial.C u1 * Polynomial.X + Polynomial.C u0) * Polynomial.C f := by
        rw [hu1, hu0]; simp only [map_mul]; ring
      rw [heq]; exact Ideal.mul_mem_left I _ hf_mem
    have hQ3_mem : Polynomial.C (T0 f) ^ 2 * Q3Poly f ∈ I := by
      rw [pseudo_div_Q3Poly_Q2Poly]
      exact Ideal.add_mem I (Ideal.mul_mem_left I _ hQ2_mem) hrem
    have hdt := DT_Q2Poly_eq_Q3Poly f
    have heq : Polynomial.C (fz f * T0 f ^ 2) * DT f (Q2Poly f) =
        Polynomial.C (T0 f) ^ 2 * Q3Poly f +
        3 * Polynomial.C (T0 f) ^ 2 * DT f (Polynomial.C (fz f)) * Q2Poly f := by
      have hmul := congrArg (fun x => Polynomial.C (T0 f) ^ 2 * x) hdt
      simp only [map_mul, map_pow]
      linear_combination hmul
    rw [heq]
    exact Ideal.add_mem I hQ3_mem (Ideal.mul_mem_left I _ hQ2_mem)
  have hDT_inv : ∀ H ∈ I, Polynomial.C (fz f * T0 f ^ 2) * DT f H ∈ I := by
    intro H hH
    rw [Ideal.mem_span_pair] at hH
    obtain ⟨a, b, rfl⟩ := hH
    rw [DT_add, DT_mul, DT_mul, DT_C_self, mul_zero, zero_add]
    have heq : Polynomial.C (fz f * T0 f ^ 2) *
        (Polynomial.C f * DT f a + (b * DT f (Q2Poly f) + Q2Poly f * DT f b)) =
        (Polynomial.C (fz f * T0 f ^ 2) * DT f a) * Polynomial.C f +
        (Polynomial.C (fz f * T0 f ^ 2) * DT f b) * Q2Poly f +
        b * (Polynomial.C (fz f * T0 f ^ 2) * DT f (Q2Poly f)) := by ring
    rw [heq]
    exact Ideal.add_mem I
      (Ideal.add_mem I (Ideal.mul_mem_left I _ hf_mem) (Ideal.mul_mem_left I _ hQ2_mem))
      (Ideal.mul_mem_left I _ hDT_Q2_mem)
  intro k hk
  induction k with
  | zero =>
    rw [Nat.mul_zero, pow_zero, one_mul, coeff_zero_shiftPoly]
    exact hf_mem
  | succ k ih =>
    have hk_le : k ≤ f.totalDegree := by omega
    have hprev := ih hk_le
    set W := Polynomial.C (fz f * T0 f)
    have hDT_prev : Polynomial.C (fz f * T0 f ^ 2) * DT f (W ^ (4 * k) * (shiftPoly f f).coeff k) ∈ I :=
      hDT_inv _ hprev
    have hDT_Fk : W ^ (4 * k + 1) * Polynomial.C (fz f * T0 f ^ 2) *
        DT f ((shiftPoly f f).coeff k) ∈ I := by
      have h1 : W * (Polynomial.C (fz f * T0 f ^ 2) * DT f (W ^ (4 * k) * (shiftPoly f f).coeff k)) ∈ I :=
        Ideal.mul_mem_left I _ hDT_prev
      have h2 : ((4 * k : ℕ) : (Poly3 K)[X]) * Polynomial.C (fz f * T0 f ^ 2) * DT f W *
          (W ^ (4 * k) * (shiftPoly f f).coeff k) ∈ I :=
        Ideal.mul_mem_left I _ hprev
      have heq : W ^ (4 * k + 1) * Polynomial.C (fz f * T0 f ^ 2) * DT f ((shiftPoly f f).coeff k) =
          W * (Polynomial.C (fz f * T0 f ^ 2) * DT f (W ^ (4 * k) * (shiftPoly f f).coeff k)) -
          ((4 * k : ℕ) : (Poly3 K)[X]) * Polynomial.C (fz f * T0 f ^ 2) * DT f W *
            (W ^ (4 * k) * (shiftPoly f f).coeff k) := by
        rw [DT_mul, DT_pow]
        cases k with
        | zero => simp; ring
        | succ m =>
          have h4 : 4 * (m + 1) = (4 * m + 3) + 1 := by omega
          rw [h4, Nat.add_sub_cancel, pow_succ W (4 * m + 3), pow_succ W ((4 * m + 3) + 1)]
          ring
      rw [heq]
      exact Ideal.sub_mem I h1 h2
    have hrec := coeff_shiftPoly_recurrence f k
    have hW_id : W ^ (4 * (k + 1)) =
        Polynomial.C (T0 f) * Polynomial.C (fz f) * (W ^ (4 * k + 3)) := by
      have h4 : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
      rw [h4, pow_succ]
      simp only [W, map_mul]; ring
    have hW3_id : W ^ (4 * k + 3) =
        Polynomial.C (fz f) * (W ^ (4 * k + 1) * Polynomial.C (fz f * T0 f ^ 2)) := by
      have h3 : 4 * k + 3 = (4 * k + 1) + 2 := by omega
      rw [h3, pow_add, pow_two]
      simp only [W, map_mul, map_pow]; ring
    have hscaled : ((k + 1 : ℕ) : (Poly3 K)[X]) *
        (W ^ (4 * (k + 1)) * (shiftPoly f f).coeff (k + 1)) ∈ I := by
      have heq : ((k + 1 : ℕ) : (Poly3 K)[X]) *
          (W ^ (4 * (k + 1)) * (shiftPoly f f).coeff (k + 1)) =
          Polynomial.C (T0 f) * W ^ (4 * k + 3) *
            (((k + 1 : ℕ) : (Poly3 K)[X]) * Polynomial.C (fz f) * (shiftPoly f f).coeff (k + 1)) := by
        rw [hW_id]; ring
      rw [heq, hrec]
      have hterm1 : Polynomial.C (T0 f) * Polynomial.C (fz f) ^ 2 *
          (W ^ (4 * k + 1) * Polynomial.C (fz f * T0 f ^ 2) * DT f ((shiftPoly f f).coeff k)) ∈ I :=
        Ideal.mul_mem_left I _ hDT_Fk
      have hterm2 : Polynomial.C (T0 f) * W ^ 3 * ((k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f))) *
          (W ^ (4 * k) * (shiftPoly f f).coeff k) ∈ I :=
        Ideal.mul_mem_left I _ hprev
      have hterm3 : Polynomial.C (T0 f) * W ^ (4 * k + 3) *
          (if k = 0 then 0 else (shiftPoly f (fz f)).coeff (k - 1)) * Q2Poly f ∈ I :=
        Ideal.mul_mem_left I _ hQ2_mem
      have hcomb : Polynomial.C (T0 f) * W ^ (4 * k + 3) *
          (Polynomial.C (fz f) * DT f ((shiftPoly f f).coeff k) -
           (k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f)) * (shiftPoly f f).coeff k -
           Q2Poly f * (if k = 0 then 0 else (shiftPoly f (fz f)).coeff (k - 1))) =
          Polynomial.C (T0 f) * Polynomial.C (fz f) ^ 2 *
            (W ^ (4 * k + 1) * Polynomial.C (fz f * T0 f ^ 2) * DT f ((shiftPoly f f).coeff k)) -
          Polynomial.C (T0 f) * W ^ 3 * ((k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f))) *
            (W ^ (4 * k) * (shiftPoly f f).coeff k) -
          Polynomial.C (T0 f) * W ^ (4 * k + 3) *
            (if k = 0 then 0 else (shiftPoly f (fz f)).coeff (k - 1)) * Q2Poly f := by
        have hpow3 : W ^ (4 * k + 3) = W ^ 3 * W ^ (4 * k) := by rw [pow_add, mul_comm]
        linear_combination Polynomial.C (T0 f) * Polynomial.C (fz f) * DT f ((shiftPoly f f).coeff k) * hW3_id -
          Polynomial.C (T0 f) * ((k : (Poly3 K)[X]) * DT f (Polynomial.C (fz f))) *
            (shiftPoly f f).coeff k * hpow3
      rw [hcomb]
      exact Ideal.sub_mem I (Ideal.sub_mem I hterm1 hterm2) hterm3
    have hk1_ne : ((k + 1 : ℕ) : K) ≠ 0 := by
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff K p (k + 1)).mp h0
      have hp_le := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    have hinv : Polynomial.C (MvPolynomial.C ((k + 1 : ℕ) : K)⁻¹) *
        (((k + 1 : ℕ) : (Poly3 K)[X]) * (W ^ (4 * (k + 1)) * (shiftPoly f f).coeff (k + 1))) =
        W ^ (4 * (k + 1)) * (shiftPoly f f).coeff (k + 1) := by
      have hcast : ((k + 1 : ℕ) : (Poly3 K)[X]) = Polynomial.C (MvPolynomial.C ((k + 1 : ℕ) : K)) := by
        simp
      rw [hcast, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hk1_ne, map_one, map_one, one_mul]
    rw [← hinv]
    exact Ideal.mul_mem_left I _ hscaled

/-- Construct the tangent line through `p0` with x-slope `1`, y-slope `m0`, z-slope `-(fx + m0 fy)/fz`. -/
def tangentLine (f : Poly3 K) (p0 : Pt3 K) (m0 : K) : Line3 K :=
  ⟨p0, (1, m0, -(eval3 (fx f) p0 + m0 * eval3 (fy f) p0) / eval3 (fz f) p0),
    by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩

/-- Under `f ∣ L1Poly f ∧ f ∣ L0Poly f`, every root `m0` of `Q2(p0, m) = 0` at a point `p0 ∈ V(f)`
with `fz(p0) ≠ 0, T0(p0) ≠ 0` produces a full line `tangentLine f p0 m0 ⊂ V(f)`. -/
theorem tangentLine_restrict_eq_zero [Infinite K] {p : ℕ} [CharP K p]
    (f : Poly3 K) (hdegp : f.totalDegree < p)
    (hL1 : f ∣ L1Poly f) (hL0 : f ∣ L0Poly f)
    (p0 : Pt3 K) (m0 : K)
    (hfp0 : eval3 f p0 = 0) (hfz0 : eval3 (fz f) p0 ≠ 0) (hT0 : eval3 (T0 f) p0 ≠ 0)
    (hQ2 : eval3 (R0 f) p0 + 2 * eval3 (S0 f) p0 * m0 + eval3 (T0 f) p0 * m0 ^ 2 = 0) :
    (tangentLine f p0 m0).restrict f = 0 := by
  have hmem := coeff_shiftPoly_mem_ideal_of_L1_L0 f hdegp hL1 hL0
  have hmap0 : (shiftPoly f f).map (evalRT p0 m0) = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hk : k ≤ f.totalDegree
    · have hm := hmem k hk
      rw [Ideal.mem_span_pair] at hm
      obtain ⟨a, b, hab⟩ := hm
      have hev := congrArg (evalRT p0 m0) hab
      rw [map_add, map_mul, map_mul, evalRT_C, evalRT_Q2Poly, hfp0, hQ2, mul_zero, mul_zero, add_zero,
        map_mul, map_pow, evalRT_C, eval3_mul] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ (mul_ne_zero hfz0 hT0))
    · have hgt : (shiftPoly f f).natDegree < k :=
        lt_of_le_of_lt (natDegree_shiftPoly_le f f) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  rw [Line3.restrict_eq_zero_iff_forall]
  intro t
  have h0 := congrArg (Polynomial.eval (t / eval3 (fz f) p0)) hmap0
  rw [eval_shiftPoly, Polynomial.eval_zero] at h0
  have hpt : (tangentLine f p0 m0).point t =
      (p0.1 + eval3 (fz f) p0 * (t / eval3 (fz f) p0),
       p0.2.1 + eval3 (fz f) p0 * m0 * (t / eval3 (fz f) p0),
       p0.2.2 - (eval3 (fx f) p0 + eval3 (fy f) p0 * m0) * (t / eval3 (fz f) p0)) := by
    simp only [tangentLine, Line3.point]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · field_simp [hfz0]
    · field_simp [hfz0]
    · field_simp [hfz0]; ring
  rw [hpt]
  exact h0

/-! ### Part 5: Exact two-line characterization at generic points -/

/-- A line `L ⊂ V(f)` with direction `(0, 1, n)` forces `T0 f` to vanish everywhere along `L`. -/
lemma line_vy_vanishing_T0 (f : Poly3 K) (L : Line3 K) (n : K)
    (hv : L.v = (0, 1, n)) (hL : L.restrict f = 0) :
    ∀ t : K, eval3 (T0 f) (L.point t) = 0 := by
  have h1_poly : L.restrict (fy f + MvPolynomial.C n * fz f) = 0 := by
    have hd := congrArg Polynomial.derivative hL
    rw [derivative_restrict, hv, Polynomial.derivative_zero] at hd
    have h0 : Polynomial.C (0 : K) = 0 := map_zero _
    have h1 : Polynomial.C (1 : K) = 1 := map_one _
    rw [h0, h1, zero_mul, zero_add, one_mul] at hd
    simpa [Line3.restrict_add, Line3.restrict_mul, Line3.restrict, Polynomial.algebraMap_eq] using hd
  have hrel : L.restrict (fz f) * Polynomial.C n = -L.restrict (fy f) := by
    have h0 : L.restrict (fy f) + Polynomial.C n * L.restrict (fz f) = 0 := by
      simpa [Line3.restrict_add, Line3.restrict_mul, Line3.restrict, Polynomial.algebraMap_eq] using h1_poly
    linear_combination h0
  have hstep : ∀ P : Poly3 K,
      L.restrict (fz f) * Polynomial.derivative (L.restrict P) = L.restrict (DyPoly f P) := by
    intro P
    rw [derivative_restrict, hv]
    have h0 : Polynomial.C (0 : K) = 0 := map_zero _
    have h1 : Polynomial.C (1 : K) = 1 := map_one _
    rw [h0, h1, zero_mul, zero_add, one_mul]
    have hrhs : L.restrict (DyPoly f P) =
        L.restrict (fz f) * L.restrict (fy P) - L.restrict (fy f) * L.restrict (fz P) := by
      unfold DyPoly Line3.restrict; simp
    rw [hrhs]
    linear_combination L.restrict (fz P) * hrel
  have hT_poly : L.restrict (T0 f) = 0 := by
    have hd := congrArg Polynomial.derivative h1_poly
    rw [Polynomial.derivative_zero] at hd
    have hmul := congrArg (fun q => L.restrict (fz f) * (L.restrict (fz f) * q)) hd
    simp only [mul_zero] at hmul
    have hlin : L.restrict (fy f + MvPolynomial.C n * fz f) =
        L.restrict (fy f) + Polynomial.C n * L.restrict (fz f) := by
      unfold Line3.restrict; simp [Polynomial.algebraMap_eq]
    rw [hlin, map_add, Polynomial.derivative_C_mul, mul_add] at hmul
    have hcomm : L.restrict (fz f) * (Polynomial.C n * Polynomial.derivative (L.restrict (fz f))) =
        Polynomial.C n * (L.restrict (fz f) * Polynomial.derivative (L.restrict (fz f))) := by ring
    rw [hcomm, hstep (fy f), hstep (fz f)] at hmul
    have hT_exp : L.restrict (T0 f) =
        -(L.restrict (fz f) * L.restrict (DyPoly f (fy f)) -
          L.restrict (fy f) * L.restrict (DyPoly f (fz f))) := by
      unfold T0 Line3.restrict; simp
    rw [hT_exp]
    linear_combination -hmul + L.restrict (DyPoly f (fz f)) * hrel
  intro t
  have h := congrArg (Polynomial.eval t) hT_poly
  rw [Line3.eval_restrict, Polynomial.eval_zero] at h
  exact h

/-- Any two lines with the same point `p0` and proportional directions have the exact same point set. -/
lemma line_pts_eq_of_mem_of_dir_scale {L1 L2 : Line3 K} {p0 : Pt3 K} {c : K}
    (hc : c ≠ 0) (hp1 : p0 ∈ L1.pts) (hp2 : p0 ∈ L2.pts)
    (hv : L1.v = (c * L2.v.1, c * L2.v.2.1, c * L2.v.2.2)) :
    L1.pts = L2.pts := by
  obtain ⟨t1, ht1⟩ := hp1
  obtain ⟨t2, ht2⟩ := hp2
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t2 + c * (t - t1), ?_⟩
    have h1 := congrArg Prod.fst ht1; have h2 := congrArg (fun z => z.2.1) ht1
    have h3 := congrArg (fun z => z.2.2) ht1
    have g1 := congrArg Prod.fst ht2; have g2 := congrArg (fun z => z.2.1) ht2
    have g3 := congrArg (fun z => z.2.2) ht2
    have v1 := congrArg Prod.fst hv; have v2 := congrArg (fun z => z.2.1) hv
    have v3 := congrArg (fun z => z.2.2) hv
    simp only [Line3.point] at h1 h2 h3 g1 g2 g3 ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [v1] at h1 ⊢; linear_combination g1 - h1
    · rw [v2] at h2 ⊢; linear_combination g2 - h2
    · rw [v3] at h3 ⊢; linear_combination g3 - h3
  · rintro ⟨s, rfl⟩
    refine ⟨t1 + c⁻¹ * (s - t2), ?_⟩
    have h1 := congrArg Prod.fst ht1; have h2 := congrArg (fun z => z.2.1) ht1
    have h3 := congrArg (fun z => z.2.2) ht1
    have g1 := congrArg Prod.fst ht2; have g2 := congrArg (fun z => z.2.1) ht2
    have g3 := congrArg (fun z => z.2.2) ht2
    have v1 := congrArg Prod.fst hv; have v2 := congrArg (fun z => z.2.1) hv
    have v3' := congrArg (fun z => z.2.2) hv
    simp only [Line3.point] at h1 h2 h3 g1 g2 g3 ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [v1] at h1 ⊢; field_simp [hc]; linear_combination h1 - g1
    · rw [v2] at h2 ⊢; field_simp [hc]; linear_combination h2 - g2
    · rw [v3'] at h3 ⊢; field_simp [hc]; linear_combination h3 - g3

/-- Any line `L ⊂ V(f)` passing through a point `p0` where `fz(p0) ≠ 0` and `T0(p0) ≠ 0`
must have `L.v.1 ≠ 0` and coincides with `tangentLine f p0 m` for a root `m` of `Q2(p0, m) = 0`. -/
lemma line_through_point_eq_tangentLine [Infinite K] (f : Poly3 K) (L : Line3 K) (p0 : Pt3 K)
    (hL : L.restrict f = 0) (hp0 : p0 ∈ L.pts)
    (hfz0 : eval3 (fz f) p0 ≠ 0) (hT0 : eval3 (T0 f) p0 ≠ 0) :
    ∃ m : K,
      eval3 (R0 f) p0 + 2 * eval3 (S0 f) p0 * m + eval3 (T0 f) p0 * m ^ 2 = 0 ∧
      L.pts = (tangentLine f p0 m).pts := by
  obtain ⟨t0, ht0⟩ := hp0
  have hv1 : L.v.1 ≠ 0 := by
    intro h0
    by_cases hv2 : L.v.2.1 = 0
    · have hv3 : L.v.2.2 ≠ 0 := by
        intro h3; apply L.v_ne; exact Prod.ext h0 (Prod.ext hv2 h3)
      have hd := congrArg (fun q => (Polynomial.derivative q).eval t0) hL
      rw [derivative_restrict, h0, hv2, Polynomial.derivative_zero, Polynomial.eval_zero] at hd
      simp only [map_zero, zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_C,
        Line3.eval_restrict, ht0] at hd
      exact hv3 ((mul_eq_zero.mp hd).resolve_right hfz0)
    · -- Reparametrize L with direction (0, 1, L.v.2.2 / L.v.2.1)
      let L' : Line3 K := ⟨p0, (0, 1, L.v.2.2 / L.v.2.1),
        by intro h; exact one_ne_zero (congrArg (fun z => z.2.1) h)⟩
      have hpts : L.pts = L'.pts := by
        apply line_pts_eq_of_mem_of_dir_scale hv2 ⟨t0, ht0⟩ ⟨0, by simp [L', Line3.point]⟩
        simp only [L']
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [h0, mul_zero]
        · rw [mul_one]
        · field_simp [hv2]
      have hL' : L'.restrict f = 0 := by
        rw [Line3.restrict_eq_zero_iff_forall]
        intro t
        have hmem : L'.point t ∈ L.pts := hpts ▸ ⟨t, rfl⟩
        obtain ⟨s, hs⟩ := hmem
        rw [← hs]
        exact (Line3.restrict_eq_zero_iff_forall L f).mp hL s
      have hT := line_vy_vanishing_T0 f L' (L.v.2.2 / L.v.2.1) rfl hL' 0
      simp only [L', Line3.point, zero_mul, add_zero] at hT
      exact hT0 hT
  let m := L.v.2.1 / L.v.1
  let n := L.v.2.2 / L.v.1
  let L' : Line3 K := ⟨p0, (1, m, n), by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩
  have hpts : L.pts = L'.pts := by
    apply line_pts_eq_of_mem_of_dir_scale hv1 ⟨t0, ht0⟩ ⟨0, by simp [L', Line3.point]⟩
    simp only [L', m, n]
    refine Prod.ext (by ring) (Prod.ext (by field_simp [hv1]) (by field_simp [hv1]))
  have hL' : L'.restrict f = 0 := by
    rw [Line3.restrict_eq_zero_iff_forall]
    intro t
    obtain ⟨s, hs⟩ : L'.point t ∈ L.pts := hpts ▸ ⟨t, rfl⟩
    rw [← hs]
    exact (Line3.restrict_eq_zero_iff_forall L f).mp hL s
  have hvan := line_vanishing_Q2_Q3_Flec f L' m n rfl hL' 0
  simp only [L', Line3.point, zero_mul, add_zero] at hvan
  have hn : n = -(eval3 (fx f) p0 + m * eval3 (fy f) p0) / eval3 (fz f) p0 := by
    field_simp [hfz0]
    linear_combination hvan.1
  have hL'_eq : L' = tangentLine f p0 m := by
    unfold tangentLine L'
    congr 1
    exact Prod.ext rfl (Prod.ext rfl hn)
  exact ⟨m, hvan.2.1, by rw [hpts, hL'_eq]⟩

/-- Over an algebraically closed field of char `≠ 2`, a quadratic `a + 2 b m + c m^2 = 0` with
`c ≠ 0` and `b^2 - a c ≠ 0` has exactly two distinct roots `m1 ≠ m2`, with `m1 + m2 = -2 b / c`. -/
lemma quadratic_two_roots [IsAlgClosed K] (hchar2 : (2 : K) ≠ 0) (a b c : K)
    (hc : c ≠ 0) (hdisc : b ^ 2 - a * c ≠ 0) :
    ∃ m1 m2 : K, m1 ≠ m2 ∧
      a + 2 * b * m1 + c * m1 ^ 2 = 0 ∧
      a + 2 * b * m2 + c * m2 ^ 2 = 0 ∧
      (∀ m : K, a + 2 * b * m + c * m ^ 2 = 0 → m = m1 ∨ m = m2) ∧
      m1 + m2 = -(2 * b) / c := by
  let P : K[X] := Polynomial.X ^ 2 - Polynomial.C (b ^ 2 - a * c)
  have hdeg : P.degree ≠ 0 := by
    have hnat : P.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 : K[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have h2 : (Polynomial.C (b ^ 2 - a * c) : K[X]).natDegree = 0 := Polynomial.natDegree_C _
      have := Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega : (Polynomial.C (b ^ 2 - a * c) : K[X]).natDegree < (Polynomial.X ^ 2 : K[X]).natDegree)
      simpa [P, h1] using this
    intro h0
    have h0' : P.degree = (0 : ℕ) := by simpa using h0
    have := Polynomial.natDegree_eq_of_degree_eq_some h0'
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  have hr2 : r ^ 2 = b ^ 2 - a * c := by
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hr
    exact sub_eq_zero.mp hr
  have hr_ne : r ≠ 0 := fun h0 => hdisc (by rw [← hr2, h0, zero_pow (by omega)])
  let m1 := (-b + r) / c
  let m2 := (-b - r) / c
  refine ⟨m1, m2, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hdiff : (2 * r) / c = 0 := by
      have : m1 - m2 = (2 * r) / c := by dsimp [m1, m2]; ring
      rw [← this, heq, sub_self]
    have h2r : 2 * r = 0 := by
      have := congrArg (· * c) hdiff
      rw [div_mul_cancel₀ _ hc, zero_mul] at this; exact this
    exact hr_ne ((mul_eq_zero.mp h2r).resolve_left hchar2)
  · dsimp [m1]; field_simp [hc]; linear_combination hr2
  · dsimp [m2]; field_simp [hc]; linear_combination hr2
  · intro m hm
    have hsq : (c * m + b) ^ 2 = r ^ 2 := by linear_combination c * hm + hr2.symm
    have hfac : (c * m + b - r) * (c * m + b + r) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; dsimp [m1]; field_simp [hc]; linear_combination h1
    · right; dsimp [m2]; field_simp [hc]; linear_combination h2
  · dsimp [m1, m2]; field_simp [hc]; ring

/-- At a generic point `p0 ∈ V(f)` (`W(p0) ≠ 0`), any three lines in `V(f)` through `p0` must
have at least two equal point-sets (at most 2 lines in `V(f)` pass through `p0`). -/
lemma at_most_two_lines_through_point [IsAlgClosed K] (hchar2 : (2 : K) ≠ 0)
    (f : Poly3 K) (p0 : Pt3 K)
    (hfz0 : eval3 (fz f) p0 ≠ 0) (hT0 : eval3 (T0 f) p0 ≠ 0) (hH0 : eval3 (HessDisc f) p0 ≠ 0)
    (L1 L2 L3 : Line3 K)
    (h1 : L1.restrict f = 0) (h2 : L2.restrict f = 0) (h3 : L3.restrict f = 0)
    (hp1 : p0 ∈ L1.pts) (hp2 : p0 ∈ L2.pts) (hp3 : p0 ∈ L3.pts) :
    L1.pts = L2.pts ∨ L1.pts = L3.pts ∨ L2.pts = L3.pts := by
  have hdisc : eval3 (S0 f) p0 ^ 2 - eval3 (R0 f) p0 * eval3 (T0 f) p0 ≠ 0 := by
    simpa [HessDisc, eval3_sub, eval3_mul, eval3, map_pow] using hH0
  obtain ⟨r1, r2, _, _, _, hall, _⟩ :=
    quadratic_two_roots hchar2 (eval3 (R0 f) p0) (eval3 (S0 f) p0) (eval3 (T0 f) p0) hT0 hdisc
  obtain ⟨m1, hm1, hpts1⟩ := line_through_point_eq_tangentLine f L1 p0 h1 hp1 hfz0 hT0
  obtain ⟨m2, hm2, hpts2⟩ := line_through_point_eq_tangentLine f L2 p0 h2 hp2 hfz0 hT0
  obtain ⟨m3, hm3, hpts3⟩ := line_through_point_eq_tangentLine f L3 p0 h3 hp3 hfz0 hT0
  rcases hall m1 hm1 with rfl | rfl <;>
  rcases hall m2 hm2 with rfl | rfl <;>
  rcases hall m3 hm3 with rfl | rfl <;>
  simp [hpts1, hpts2, hpts3]

/-! ### Part 6: Planes through two intersecting lines -/

/-- Explicit degree-1 plane polynomial containing two intersecting lines with directions `(1, m1, n1)`
and `(1, m2, n2)` (`m1 ≠ m2`) meeting at `q`. -/
def planeThroughTwoLines (q : Pt3 K) (m1 n1 m2 n2 : K) : Poly3 K :=
  MvPolynomial.C (m1 * n2 - m2 * n1) * (MvPolynomial.X 0 - MvPolynomial.C q.1) +
  MvPolynomial.C (n1 - n2) * (MvPolynomial.X 1 - MvPolynomial.C q.2.1) +
  MvPolynomial.C (m2 - m1) * (MvPolynomial.X 2 - MvPolynomial.C q.2.2)

lemma eval3_planeThroughTwoLines (q p : Pt3 K) (m1 n1 m2 n2 : K) :
    eval3 (planeThroughTwoLines q m1 n1 m2 n2) p =
      (m1 * n2 - m2 * n1) * (p.1 - q.1) + (n1 - n2) * (p.2.1 - q.2.1) +
      (m2 - m1) * (p.2.2 - q.2.2) := by
  simp [planeThroughTwoLines, eval3_add, eval3_sub, eval3_mul, eval3_C, eval3]

lemma planeThroughTwoLines_ne_zero (q : Pt3 K) (m1 n1 m2 n2 : K) (hm : m1 ≠ m2) :
    planeThroughTwoLines q m1 n1 m2 n2 ≠ 0 := by
  intro h0
  have hv := congrArg (fun P => eval3 P (q.1, q.2.1, q.2.2 + 1)) h0
  rw [eval3_planeThroughTwoLines] at hv
  simp only [eval3, map_zero, sub_self, mul_zero, zero_add, add_sub_cancel_left, mul_one] at hv
  exact hm (sub_eq_zero.mp hv).symm

lemma totalDegree_planeThroughTwoLines_le (q : Pt3 K) (m1 n1 m2 n2 : K) :
    (planeThroughTwoLines q m1 n1 m2 n2).totalDegree ≤ 1 := by
  unfold planeThroughTwoLines
  have hlin : ∀ (a c : K) (i : Fin 3),
      (MvPolynomial.C a * (MvPolynomial.X i - MvPolynomial.C c) : Poly3 K).totalDegree ≤ 1 := by
    intro a c i
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X i).le ?_)
    rw [← map_neg MvPolynomial.C, MvPolynomial.totalDegree_C]; omega
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hlin _ _ 2))
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hlin _ _ 0) (hlin _ _ 1))

lemma planeThroughTwoLines_vanish_line (q : Pt3 K) (m1 n1 m2 n2 : K) (L : Line3 K)
    (hq : q ∈ L.pts) (hv : L.v = (1, m1, n1) ∨ L.v = (1, m2, n2)) :
    ∀ p ∈ L.pts, eval3 (planeThroughTwoLines q m1 n1 m2 n2) p = 0 := by
  obtain ⟨t0, ht0⟩ := hq
  rintro p ⟨t, rfl⟩
  rw [eval3_planeThroughTwoLines]
  have h1 := congrArg Prod.fst ht0; have h2 := congrArg (fun z => z.2.1) ht0
  have h3 := congrArg (fun z => z.2.2) ht0
  simp only [Line3.point] at h1 h2 h3 ⊢
  rcases hv with hv1 | hv2
  · rw [hv1] at h1 h2 h3 ⊢
    linear_combination (m1 * n2 - m2 * n1) * h1 + (n1 - n2) * h2 + (m2 - m1) * h3
  · rw [hv2] at h1 h2 h3 ⊢
    linear_combination (m1 * n2 - m2 * n1) * h1 + (n1 - n2) * h2 + (m2 - m1) * h3

/-- If a line `μ` contains two distinct points `a ≠ b` on a plane `H` (`deg ≤ 1`), then `μ ⊂ V(H)`. -/
lemma line_subset_plane_of_two_pts [Infinite K] (H : Poly3 K) (hdeg : H.totalDegree ≤ 1)
    (μ : Line3 K) (a b : Pt3 K) (hab : a ≠ b) (ha : a ∈ μ.pts) (hb : b ∈ μ.pts)
    (hHa : eval3 H a = 0) (hHb : eval3 H b = 0) :
    ∀ p ∈ μ.pts, eval3 H p = 0 := by
  classical
  obtain ⟨ta, hta⟩ := ha
  obtain ⟨tb, htb⟩ := hb
  have ht_ne : ta ≠ tb := fun h => hab (by rw [← hta, ← htb, h])
  have hdeg_r : (μ.restrict H).natDegree ≤ 1 := (Line3.natDegree_restrict_le μ H).trans hdeg
  have hr0 : μ.restrict H = 0 := by
    by_contra hne
    have hcard := Polynomial.card_roots' (μ.restrict H)
    have hta_mem : ta ∈ (μ.restrict H).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Line3.eval_restrict, hta]; exact hHa
    have htb_mem : tb ∈ (μ.restrict H).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Line3.eval_restrict, htb]; exact hHb
    have hle : 2 ≤ (μ.restrict H).roots.card := by
      have hsub : ({ta, tb} : Finset K).val ⊆ (μ.restrict H).roots := by
        intro x hx; simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hnodup : ({ta, tb} : Finset K).val.Nodup := Finset.nodup _
      have hcard2 : ({ta, tb} : Finset K).card = 2 := Finset.card_pair ht_ne
      have hle' := Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
      have hcard_eq : ({ta, tb} : Finset K).val.card = 2 := hcard2
      omega
    omega
  rintro p ⟨t, rfl⟩
  exact (Line3.restrict_eq_zero_iff_forall μ H).mp hr0 t

end

end Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.DoublyRuled

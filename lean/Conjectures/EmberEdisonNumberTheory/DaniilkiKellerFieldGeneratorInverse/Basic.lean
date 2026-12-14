import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Basic.lean
-/

open MvPolynomial

namespace RationalFibre

lemma hom_apply_ne_zero {A B : Type*} [Field A] [Semiring B] [Nontrivial B]
    (f : A →+* B) {a : A} : f a ≠ 0 ↔ a ≠ 0 := by
  constructor
  · rintro h rfl
    exact h (map_zero f)
  · intro h ha
    exact h (f.injective (ha.trans (map_zero f).symm))

 
abbrev Poly2 (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]

 
noncomputable def jac (F G : Poly2 K) : Poly2 K :=
  pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G


 
def IsKeller (F G : Poly2 K) : Prop := IsUnit (jac F G)

 
noncomputable def polyMap (F G : Poly2 K) : Poly2 K →ₐ[K] Poly2 K := aeval ![F, G]

 
def IsAut (F G : Poly2 K) : Prop := Function.Bijective (polyMap F G)

@[simp] lemma polyMap_X0 (F G : Poly2 K) : polyMap F G (X 0) = F := by simp [polyMap]
@[simp] lemma polyMap_X1 (F G : Poly2 K) : polyMap F G (X 1) = G := by simp [polyMap]

 
theorem isKeller_iff (F G : Poly2 K) : IsKeller F G ↔ ∃ c : K, c ≠ 0 ∧ jac F G = C c := by
  unfold IsKeller
  rw [isUnit_iff_eq_C_of_isReduced]
  simp only [isUnit_iff_ne_zero]

 

lemma jac_add_right (F G H : Poly2 K) : jac F (G + H) = jac F G + jac F H := by
  simp only [jac, map_add]; ring

lemma jac_sub_right (F G H : Poly2 K) : jac F (G - H) = jac F G - jac F H := by
  simp only [jac, map_sub]; ring

lemma jac_add_left (F G H : Poly2 K) : jac (F + H) G = jac F G + jac H G := by
  simp only [jac, map_add]; ring

lemma jac_C_mul_right (F G : Poly2 K) (c : K) : jac F (C c * G) = C c * jac F G := by
  simp only [jac, pderiv_C_mul]; ring

lemma jac_C_mul_left (F G : Poly2 K) (c : K) : jac (C c * F) G = C c * jac F G := by
  simp only [jac, pderiv_C_mul]; ring

lemma jac_swap (F G : Poly2 K) : jac G F = -jac F G := by
  simp only [jac]; ring

lemma jac_C_left (c : K) (G : Poly2 K) : jac (C c) G = 0 := by
  simp [jac]

lemma jac_C_right (F : Poly2 K) (c : K) : jac F (C c) = 0 := by
  simp [jac]

 
lemma jac_mul_right (F G H : Poly2 K) : jac F (G * H) = jac F G * H + G * jac F H := by
  simp only [jac, pderiv_mul]; ring

 

 
lemma pderiv_aeval_poly (i : Fin 2) (H : Poly2 K) (h : Polynomial K) :
    pderiv i (Polynomial.aeval H h) = Polynomial.aeval H (Polynomial.derivative h) * pderiv i H := by
  rw [Derivation.map_aeval, smul_eq_mul]

 
theorem jac_aeval_poly_left (H G : Poly2 K) (h : Polynomial K) :
    jac (Polynomial.aeval H h) G = Polynomial.aeval H (Polynomial.derivative h) * jac H G := by
  simp only [jac, pderiv_aeval_poly]; ring

 
theorem jac_aeval_poly_self (F : Poly2 K) (g : Polynomial K) :
    jac F (Polynomial.aeval F g) = 0 := by
  simp only [jac, pderiv_aeval_poly]; ring

 
theorem jac_add_aeval_self (F G : Poly2 K) (g : Polynomial K) :
    jac F (G + Polynomial.aeval F g) = jac F G := by
  rw [jac_add_right, jac_aeval_poly_self, add_zero]

 
theorem pderiv_aeval (f : Fin 2 → Poly2 K) (i : Fin 2) (P : Poly2 K) :
    pderiv i (aeval f P) =
      aeval f (pderiv 0 P) * pderiv i (f 0) + aeval f (pderiv 1 P) * pderiv i (f 1) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, map_add]
    fin_cases j
    · simp; ring
    · simp; ring

 
theorem jac_polyMap (F G P Q : Poly2 K) :
    jac (polyMap F G P) (polyMap F G Q) = polyMap F G (jac P Q) * jac F G := by
  simp only [jac, polyMap, pderiv_aeval, map_sub, map_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

 

lemma jac_ne_zero_of_isKeller {F G : Poly2 K} (h : IsKeller F G) : jac F G ≠ 0 :=
  h.ne_zero

lemma totalDegree_pos_left_of_isKeller {F G : Poly2 K} (h : IsKeller F G) : 0 < F.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  apply jac_ne_zero_of_isKeller h
  rw [h0, jac_C_left]

lemma totalDegree_pos_right_of_isKeller {F G : Poly2 K} (h : IsKeller F G) :
    0 < G.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  apply jac_ne_zero_of_isKeller h
  rw [h0, jac_C_right]

end RationalFibre

import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.MainC
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.C.Main2L

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/MainPatch2L.lean
-/

namespace RationalFibre

 
structure GeometricInputs2L (k : Type*) [Field k] : Prop where
   
  one_pole_rational : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 →
    ∃ t : FunField k, IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ ∧
      ∃ P : Polynomial (baseField F), algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P
   
  two_pole_laurent : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → poleCount F G = 2 →
    ∃ (t : FunField k) (n : ℕ) (p : Polynomial (baseField F)),
      1 ≤ n ∧ n < p.natDegree ∧ p.coeff 0 ≠ 0 ∧
      algebraMap (Poly2 k) (FunField k) G * t ^ n = Polynomial.aeval t p
   
  three_pole_divides : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
    3 ≤ poleCount F G → F.totalDegree ∣ G.totalDegree

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

 
theorem GeometricInputs2L.toC (H : GeometricInputs2L k) : GeometricInputsC k where
  one_pole_rational := H.one_pole_rational
  two_pole_log_form := fun F G hK hF h2 => by
    obtain ⟨t, n, p, hn, hnd, hp0, hG⟩ := H.two_pole_laurent F G hK hF h2
    exact (no_laurent_form hK hn hnd hp0 hG).elim
  three_pole_divides := H.three_pole_divides

 
theorem poleCount_ne_two_2L (H : GeometricInputs2L k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : poleCount F G ≠ 2 := by
  intro h2
  obtain ⟨t, n, p, hn, hnd, hp0, hG⟩ := H.two_pole_laurent F G hK hF h2
  exact no_laurent_form hK hn hnd hp0 hG

 
theorem keller_fieldGenerator_isAut_2L (H : GeometricInputs2L k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : IsAut F G :=
  keller_fieldGenerator_isAut_C H.toC hK hF






 

 
def HasPolyForm {k : Type*} [Field k] (F G : Poly2 k) : Prop :=
  ∃ t : FunField k, IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ ∧
    ∃ P : Polynomial (baseField F), algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P

 
def HasLaurentForm {k : Type*} [Field k] (F G : Poly2 k) : Prop :=
  ∃ t : FunField k, IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ ∧
    ∃ (n : ℕ) (p : Polynomial (baseField F)), 1 ≤ n ∧ n < p.natDegree ∧ p.coeff 0 ≠ 0 ∧
      algebraMap (Poly2 k) (FunField k) G * t ^ n = Polynomial.aeval t p

 
structure GeometricInputsSplit (k : Type*) [Field k] : Prop where
   
  three_pole_divides : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
    ¬ HasPolyForm F G → ¬ HasLaurentForm F G → F.totalDegree ∣ G.totalDegree

lemma algebraMap_shear (F : Poly2 k) (c : k) (m : ℕ) :
    algebraMap (baseField F) (FunField k) (algebraMap k (baseField F) c * Fk F ^ m) =
      algebraMap (Poly2 k) (FunField k) (MvPolynomial.C c * F ^ m) := by
  rw [map_mul, map_pow, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k (Poly2 k) (FunField k), MvPolynomial.algebraMap_eq]
  rfl

lemma hasPolyForm_of_shear {F G : Poly2 k} (c : k) (m : ℕ)
    (h : HasPolyForm F (G - MvPolynomial.C c * F ^ m)) : HasPolyForm F G := by
  obtain ⟨t, ht, P, hP⟩ := h
  refine ⟨t, ht, P + Polynomial.C (algebraMap k (baseField F) c * Fk F ^ m), ?_⟩
  rw [map_add, Polynomial.aeval_C, algebraMap_shear, ← hP, map_sub, sub_add_cancel]

lemma hasLaurentForm_of_shear {F G : Poly2 k} (c : k) (m : ℕ)
    (h : HasLaurentForm F (G - MvPolynomial.C c * F ^ m)) : HasLaurentForm F G := by
  obtain ⟨t, ht, n, p, hn, hnd, hp0, hG⟩ := h
  set e := algebraMap k (baseField F) c * Fk F ^ m
  have hdeg : (Polynomial.C e * Polynomial.X ^ n).natDegree < p.natDegree :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le e n) hnd
  refine ⟨t, ht, n, p + Polynomial.C e * Polynomial.X ^ n, hn, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg]; exact hnd
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero]; exact hp0
  · rw [map_add, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, algebraMap_shear, ← hG,
      map_sub]
    ring

 
theorem keller_fieldGenerator_isAut_split (H : GeometricInputsSplit k) {F G : Poly2 k}
    (hK : IsKeller F G) (hF : IsFieldGenerator F) : IsAut F G := by
  by_cases hP : HasPolyForm F G
  · obtain ⟨t, ht, P, hP⟩ := hP
    exact isAut_of_poly_in_generator hK ht hP
  by_cases hL : HasLaurentForm F G
  · obtain ⟨t, -, n, p, hn, hnd, hp0, hG⟩ := hL
    exact (no_laurent_form hK hn hnd hp0 hG).elim
  refine shear_descent F (fun G => ¬ HasPolyForm F G ∧ ¬ HasLaurentForm F G) ?_ ?_ G hK ⟨hP, hL⟩
  · rintro G c m ⟨h1, h2⟩
    exact ⟨fun h => h1 (hasPolyForm_of_shear c m h), fun h => h2 (hasLaurentForm_of_shear c m h)⟩
  · rintro G hK' ⟨h1, h2⟩ hna
    exact H.three_pole_divides F G hK' hF hna h1 h2

end RationalFibre

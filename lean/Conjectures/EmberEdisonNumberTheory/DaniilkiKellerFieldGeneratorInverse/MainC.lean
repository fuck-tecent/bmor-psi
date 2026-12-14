import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.MainB
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.FibrePrime

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/MainC.lean
-/

open MvPolynomial

namespace RationalFibre

 
structure GeometricInputsC (k : Type*) [Field k] : Prop where
   
  one_pole_rational : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 →
    ∃ t : FunField k, IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ ∧
      ∃ P : Polynomial (baseField F), algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P
   
  two_pole_log_form : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → poleCount F G = 2 →
    ∃ (t : FunField k) (n : ℕ) (p : Polynomial (baseField F)) (c : baseField F),
      Transcendental (baseField F) t ∧ c ≠ 0 ∧
      algebraMap (Poly2 k) (FunField k) G * t ^ n = Polynomial.aeval t p ∧
      Polynomial.aeval t
          (Polynomial.X * Polynomial.derivative p - (n : Polynomial (baseField F)) * p)
        = algebraMap (baseField F) (FunField k) c * t ^ n
   
  three_pole_divides : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
    3 ≤ poleCount F G → F.totalDegree ∣ G.totalDegree

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

 
theorem isAut_of_poly_in_generator {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htop : IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤)
    {P : Polynomial (baseField F)} (hP : algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P) :
    IsAut F G :=
  isAut_of_generator_of_irreducible hK htop hP (fibres_irreducible_of_generator hK htop hP)

 
theorem GeometricInputsC.toB (H : GeometricInputsC k) : GeometricInputsB k where
  one_pole_rational := H.one_pole_rational
  fibres_irreducible := fun _ _ _ hK htop ⟨_, hP⟩ c => fibres_irreducible_of_generator hK htop hP c
  two_pole_log_form := H.two_pole_log_form
  three_pole_divides := H.three_pole_divides

 
theorem keller_fieldGenerator_isAut_C (H : GeometricInputsC k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : IsAut F G :=
  keller_fieldGenerator_isAut_B H.toB hK hF

end RationalFibre

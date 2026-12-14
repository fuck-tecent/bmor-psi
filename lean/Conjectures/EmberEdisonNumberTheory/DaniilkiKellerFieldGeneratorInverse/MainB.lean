import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Main
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Razar2
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.PoleExists

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/MainB.lean
-/

open MvPolynomial

namespace RationalFibre

 
structure GeometricInputsB (k : Type*) [Field k] : Prop where
  
 
  one_pole_rational : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 →
    ∃ t : FunField k, IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ ∧
      ∃ P : Polynomial (baseField F), algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P
   
  fibres_irreducible : ∀ (F G : Poly2 k) (t : FunField k), IsKeller F G →
    IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ →
    (∃ P : Polynomial (baseField F), algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P) →
    ∀ c : k, Irreducible (F - C c)
   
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

 
theorem GeometricInputsB.one_pole (H : GeometricInputsB k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) (h1 : poleCount F G = 1) : IsAut F G := by
  obtain ⟨t, ht, P, hP⟩ := H.one_pole_rational F G hK hF h1
  exact isAut_of_generator_of_irreducible hK ht hP (H.fibres_irreducible F G t hK ht ⟨P, hP⟩)

 
theorem keller_fieldGenerator_isAut_B (H : GeometricInputsB k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : IsAut F G := by
  have h0 := poleCount_ne_zero hK hF
  have h2 : poleCount F G ≠ 2 := by
    intro h2
    obtain ⟨t, n, p, c, ht, hc, -, hlog⟩ := H.two_pole_log_form F G hK hF h2
    exact no_log_primitive ht n p hc hlog
  rcases Nat.lt_or_ge (poleCount F G) 3 with hlt | hge
  · exact H.one_pole hK hF (by omega)
  · refine shear_descent F (fun G => 3 ≤ poleCount F G) ?_ ?_ G hK hge
    · intro G c k hG
      show 3 ≤ poleCount F (G - C c * F ^ k)
      rw [poleCount_sub_C_mul_pow]
      exact hG
    · intro G hK' hs' hna
      exact H.three_pole_divides F G hK' hF hna hs'

end RationalFibre

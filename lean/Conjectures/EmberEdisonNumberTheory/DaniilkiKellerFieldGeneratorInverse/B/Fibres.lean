import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/B/Fibres.lean
-/

open MvPolynomial

namespace RationalFibre

variable {K : Type*} [Field K]

lemma jac_mul_mul_eq (C a b : Poly2 K) :
    jac (C * a) (C * b) =
      C * (pderiv 0 C * a * pderiv 1 b + pderiv 0 a * pderiv 1 C * b + C * pderiv 0 a * pderiv 1 b
        - pderiv 1 C * a * pderiv 0 b - pderiv 1 a * pderiv 0 C * b - C * pderiv 1 a * pderiv 0 b) := by
  simp only [jac, Derivation.leibniz, smul_eq_mul]
  ring

lemma jac_sub_C (F G : Poly2 K) (a b : K) : jac (F - C a) (G - C b) = jac F G := by
  simp [jac]

 
theorem dvd_jac_of_dvd_sub {F G C : Poly2 K} {a b : K} (hF : C ∣ F - MvPolynomial.C a)
    (hG : C ∣ G - MvPolynomial.C b) : C ∣ jac F G := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨q, hq⟩ := hG
  rw [← jac_sub_C F G a b, hp, hq, jac_mul_mul_eq]
  exact dvd_mul_right _ _

 
theorem dvd_jac_of_sq_dvd_sub {F G C : Poly2 K} {a : K} (hF : C * C ∣ F - MvPolynomial.C a) :
    C ∣ jac F G := by
  obtain ⟨p, hp⟩ := hF
  have : jac F G = jac (F - MvPolynomial.C a) G := by simp [jac]
  rw [this, hp]
  refine ⟨pderiv 0 C * p * pderiv 1 G + pderiv 0 C * p * pderiv 1 G + C * pderiv 0 p * pderiv 1 G
    - pderiv 1 C * p * pderiv 0 G - pderiv 1 C * p * pderiv 0 G - C * pderiv 1 p * pderiv 0 G, ?_⟩
  simp only [jac, Derivation.leibniz, smul_eq_mul]
  ring

 
theorem isUnit_of_dvd_sub_of_isKeller {F G C : Poly2 K} (hK : IsKeller F G) {a b : K}
    (hF : C ∣ F - MvPolynomial.C a) (hG : C ∣ G - MvPolynomial.C b) : IsUnit C :=
  isUnit_of_dvd_unit (dvd_jac_of_dvd_sub hF hG) hK

 
theorem isUnit_of_sq_dvd_sub_of_isKeller {F G C : Poly2 K} (hK : IsKeller F G) {a : K}
    (hF : C * C ∣ F - MvPolynomial.C a) : IsUnit C :=
  isUnit_of_dvd_unit (dvd_jac_of_sq_dvd_sub hF) hK

end RationalFibre

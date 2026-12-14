import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Triangular
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.TopForm
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.DegreeOne
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.TwoPole
import Mathlib.Basic.Complex.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Main.lean
-/

open MvPolynomial

namespace RationalFibre

 










 
theorem shear_descent {K : Type*} [Field K] [CharZero K] (F : Poly2 K) (S : Poly2 K → Prop)
    (hS : ∀ (G : Poly2 K) (c : K) (k : ℕ), S G → S (G - C c * F ^ k))
    (hdiv : ∀ G : Poly2 K, IsKeller F G → S G → ¬ IsAut F G → F.totalDegree ∣ G.totalDegree) :
    ∀ G : Poly2 K, IsKeller F G → S G → IsAut F G := by
  have key : ∀ n : ℕ, ∀ G : Poly2 K, G.totalDegree = n → IsKeller F G → S G → IsAut F G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G hn hK hSG
      by_contra hna
      obtain ⟨k, hk⟩ := hdiv G hK hSG hna
      by_cases hbig : 2 < F.totalDegree + G.totalDegree
      · obtain ⟨c, hc⟩ := exists_shear_lowering_degree hK (k := k) (by rw [hk, mul_comm]) hbig
        have hK' : IsKeller F (G - C c * F ^ k) := (isKeller_sub_C_mul_pow_iff F G c k).mpr hK
        have hlt : (G - C c * F ^ k).totalDegree < n := by rw [← hn]; exact hc
        have haut := ih _ hlt (G - C c * F ^ k) rfl hK' (hS G c k hSG)
        exact hna ((isAut_sub_C_mul_pow_iff F G c k).mp haut)
      · have hFpos := totalDegree_pos_left_of_isKeller hK
        have hGpos := totalDegree_pos_right_of_isKeller hK
        exact hna (isAut_of_totalDegree_le_one hK (by omega) (by omega))
  intro G hK hSG
  exact key _ G rfl hK hSG

 









 
structure GeometricInputs : Prop where
  







 
  pole_exists : ∀ F G : Poly2 ℂ, IsKeller F G → poleCount F G ≠ 0
  













 
  one_pole : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 → IsAut F G
  






















 
  two_pole_log_form : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → poleCount F G = 2 →
    ∃ (t : FunField ℂ) (n : ℕ) (p : Polynomial (baseField F)) (c : baseField F),
      Transcendental (baseField F) t ∧ c ≠ 0 ∧
      algebraMap (Poly2 ℂ) (FunField ℂ) G * t ^ n = Polynomial.aeval t p ∧
      Polynomial.aeval t
          (Polynomial.X * Polynomial.derivative p - (n : Polynomial (baseField F)) * p)
        = algebraMap (baseField F) (FunField ℂ) c * t ^ n
  














 
  three_pole_divides : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
    3 ≤ poleCount F G → F.totalDegree ∣ G.totalDegree

 

 
theorem poleCount_ne_two (H : GeometricInputs) {F G : Poly2 ℂ} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : poleCount F G ≠ 2 := by
  intro h2
  obtain ⟨t, n, p, c, ht, hc, -, hlog⟩ := H.two_pole_log_form F G hK hF h2
  exact no_log_primitive ht n p hc hlog


 
theorem isAut_of_three_le_poleCount (H : GeometricInputs) {F G : Poly2 ℂ} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) (hs : 3 ≤ poleCount F G) : IsAut F G := by
  refine shear_descent F (fun G => 3 ≤ poleCount F G) ?_ ?_ G hK hs
  · intro G c k hG
    show 3 ≤ poleCount F (G - C c * F ^ k)
    rw [poleCount_sub_C_mul_pow]
    exact hG
  · intro G hK' hs' hna
    exact H.three_pole_divides F G hK' hF hna hs'




 
theorem keller_fieldGenerator_isAut (H : GeometricInputs) {F G : Poly2 ℂ} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : IsAut F G := by
  have h0 := H.pole_exists F G hK
  have h2 := poleCount_ne_two H hK hF
  rcases Nat.lt_or_ge (poleCount F G) 3 with hlt | hge
  · exact H.one_pole F G hK hF (by omega)
  · exact isAut_of_three_le_poleCount H hK hF hge

 
theorem keller_fieldGenerator_inverse (H : GeometricInputs) {F G : Poly2 ℂ} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) :
    ∃ P Q : Poly2 ℂ, aeval ![F, G] P = X 0 ∧ aeval ![F, G] Q = X 1 := by
  have h := (keller_fieldGenerator_isAut H hK hF).2
  obtain ⟨P, hP⟩ := h (X 0)
  obtain ⟨Q, hQ⟩ := h (X 1)
  exact ⟨P, Q, hP, hQ⟩

 










 
theorem GeometricInputs.oneOfRazar
    (hirr : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 →
      ∀ c : ℂ, Irreducible (F - C c))
    (hrazar : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F →
      (∀ c : ℂ, Irreducible (F - C c)) → IsAut F G) :
    ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 → IsAut F G :=
  fun F G hK hF h1 => hrazar F G hK hF (hirr F G hK hF h1)

end RationalFibre

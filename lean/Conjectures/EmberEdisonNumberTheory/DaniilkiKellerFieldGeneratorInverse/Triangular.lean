import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Primitive

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Triangular.lean
-/

open MvPolynomial

namespace RationalFibre

variable {K : Type*} [Field K]

 
noncomputable def shearMap (c : K) (g : Polynomial K) : Poly2 K →ₐ[K] Poly2 K :=
  polyMap (X 0) (C c * X 1 + Polynomial.aeval (X 0) g)

lemma polyMap_X_X : polyMap (X 0 : Poly2 K) (X 1) = AlgHom.id K (Poly2 K) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [polyMap]

 
theorem polyMap_shear (F G : Poly2 K) (c : K) (g : Polynomial K) :
    polyMap F (C c * G + Polynomial.aeval F g) = (polyMap F G).comp (shearMap c g) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [polyMap, shearMap]
  · simp only [polyMap, shearMap, AlgHom.comp_apply, Fin.mk_one, Fin.isValue, aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul, aeval_C]
    rw [← Polynomial.aeval_algHom_apply]
    simp

lemma shearMap_comp_inv {c : K} (hc : c ≠ 0) (g : Polynomial K) :
    (shearMap c g).comp (shearMap c⁻¹ (-(Polynomial.C c⁻¹ * g))) = AlgHom.id K (Poly2 K) := by
  show (polyMap (X 0) (C c * X 1 + Polynomial.aeval (X 0) g)).comp
    (shearMap c⁻¹ (-(Polynomial.C c⁻¹ * g))) = AlgHom.id K (Poly2 K)
  rw [← polyMap_shear, ← polyMap_X_X]
  congr 1
  have h1 : C c⁻¹ * C c = (1 : Poly2 K) := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  simp only [map_neg, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  linear_combination (X 1) * h1

lemma shearMap_inv_comp {c : K} (hc : c ≠ 0) (g : Polynomial K) :
    (shearMap c⁻¹ (-(Polynomial.C c⁻¹ * g))).comp (shearMap c g) = AlgHom.id K (Poly2 K) := by
  show (polyMap (X 0) (C c⁻¹ * X 1 + Polynomial.aeval (X 0) (-(Polynomial.C c⁻¹ * g)))).comp
    (shearMap c g) = AlgHom.id K (Poly2 K)
  rw [← polyMap_shear, ← polyMap_X_X]
  congr 1
  have h1 : C c * C c⁻¹ = (1 : Poly2 K) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  simp only [map_neg, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  linear_combination (X 1 - Polynomial.aeval (X 0) g) * h1

 
theorem shearMap_bijective {c : K} (hc : c ≠ 0) (g : Polynomial K) :
    Function.Bijective (shearMap c g) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨shearMap c⁻¹ (-(Polynomial.C c⁻¹ * g)), ?_, ?_⟩
  · intro p
    have := congrArg (fun φ : Poly2 K →ₐ[K] Poly2 K => φ p) (shearMap_inv_comp hc g)
    simpa using this
  · intro p
    have := congrArg (fun φ : Poly2 K →ₐ[K] Poly2 K => φ p) (shearMap_comp_inv hc g)
    simpa using this

 
theorem isAut_shear_iff (F G : Poly2 K) {c : K} (hc : c ≠ 0) (g : Polynomial K) :
    IsAut F (C c * G + Polynomial.aeval F g) ↔ IsAut F G := by
  unfold IsAut
  rw [polyMap_shear, AlgHom.coe_comp]
  exact Function.Bijective.of_comp_iff _ (shearMap_bijective hc g)

 
theorem isAut_sub_C_mul_pow_iff (F G : Poly2 K) (c : K) (k : ℕ) :
    IsAut F (G - C c * F ^ k) ↔ IsAut F G := by
  have h := isAut_shear_iff F G (one_ne_zero (α := K)) (-(Polynomial.C c * Polynomial.X ^ k))
  have e : C (1 : K) * G + Polynomial.aeval F (-(Polynomial.C c * Polynomial.X ^ k))
      = G - C c * F ^ k := by
    simp [MvPolynomial.algebraMap_eq, sub_eq_add_neg]
  rwa [e] at h

 
theorem jac_sub_C_mul_pow (F G : Poly2 K) (c : K) (k : ℕ) :
    jac F (G - C c * F ^ k) = jac F G := by
  have h := jac_add_aeval_self F G (-(Polynomial.C c * Polynomial.X ^ k))
  have e : G + Polynomial.aeval F (-(Polynomial.C c * Polynomial.X ^ k)) = G - C c * F ^ k := by
    simp [MvPolynomial.algebraMap_eq, sub_eq_add_neg]
  rwa [e] at h

theorem isKeller_sub_C_mul_pow_iff (F G : Poly2 K) (c : K) (k : ℕ) :
    IsKeller F (G - C c * F ^ k) ↔ IsKeller F G := by
  unfold IsKeller; rw [jac_sub_C_mul_pow]

 

 
lemma exists_affine_of_totalDegree_le_one [CharZero K] {P : Poly2 K} (h : P.totalDegree ≤ 1) :
    ∃ p a b : K, P = C p + C a * X 0 + C b * X 1 ∧ pderiv 0 P = C a ∧ pderiv 1 P = C b := by
  have hd : ∀ i : Fin 2, ∃ a : K, pderiv i P = C a := by
    intro i
    by_cases h0 : P.totalDegree = 0
    · rw [totalDegree_eq_zero_iff_eq_C] at h0
      exact ⟨0, by rw [h0, pderiv_C, C_0]⟩
    · have hlt := totalDegree_pderiv_lt i (Nat.pos_of_ne_zero h0)
      have : (pderiv i P).totalDegree = 0 := by omega
      exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp this⟩
  obtain ⟨a, ha⟩ := hd 0
  obtain ⟨b, hb⟩ := hd 1
  have hz : ∀ i : Fin 2, pderiv i (P - C a * X 0 - C b * X 1) = 0 := by
    intro i
    fin_cases i
    · simp [ha]
    · simp [hb]
  have hC := eq_C_of_pderiv_eq_zero hz
  refine ⟨(P - C a * X 0 - C b * X 1).coeff 0, a, b, ?_, ha, hb⟩
  linear_combination hC


 
theorem isAut_of_totalDegree_le_one [CharZero K] {F G : Poly2 K} (hK : IsKeller F G)
    (hF : F.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1) : IsAut F G := by
  obtain ⟨p, a, b, hFe, hF0, hF1⟩ := exists_affine_of_totalDegree_le_one hF
  obtain ⟨q, c, d, hGe, hG0, hG1⟩ := exists_affine_of_totalDegree_le_one hG
  have hjac : jac F G = C (a * d - b * c) := by
    simp only [jac, hF0, hF1, hG0, hG1, C_sub, C_mul]
  have hδ : a * d - b * c ≠ 0 := by
    intro h0
    apply jac_ne_zero_of_isKeller hK
    rw [hjac, h0, C_0]
  obtain ⟨e, he⟩ : ∃ e : K, e * (a * d - b * c) = 1 := ⟨_, inv_mul_cancel₀ hδ⟩
  have hC : C e * (C a * C d - C b * C c) = (1 : Poly2 K) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  refine ⟨polyMap_injective_of_isKeller hK, ?_⟩
  
  have hFr : F ∈ (polyMap F G).range := ⟨X 0, polyMap_X0 F G⟩
  have hGr : G ∈ (polyMap F G).range := ⟨X 1, polyMap_X1 F G⟩
  have hCr : ∀ r : K, (C r : Poly2 K) ∈ (polyMap F G).range := fun r =>
    Subalgebra.algebraMap_mem _ r
  have hX0 : (X 0 : Poly2 K) = C e * (C d * (F - C p) - C b * (G - C q)) := by
    rw [hFe, hGe]; linear_combination (-(X 0 : Poly2 K)) * hC
  have hX1 : (X 1 : Poly2 K) = C e * (C a * (G - C q) - C c * (F - C p)) := by
    rw [hFe, hGe]; linear_combination (-(X 1 : Poly2 K)) * hC
  have hsub : ∀ i : Fin 2, (X i : Poly2 K) ∈ (polyMap F G).range := by
    intro i
    fin_cases i
    · show (X 0 : Poly2 K) ∈ _
      rw [hX0]
      exact Subalgebra.mul_mem _ (hCr e) (Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (hCr d) (Subalgebra.sub_mem _ hFr (hCr p)))
        (Subalgebra.mul_mem _ (hCr b) (Subalgebra.sub_mem _ hGr (hCr q))))
    · show (X 1 : Poly2 K) ∈ _
      rw [hX1]
      exact Subalgebra.mul_mem _ (hCr e) (Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (hCr a) (Subalgebra.sub_mem _ hGr (hCr q)))
        (Subalgebra.mul_mem _ (hCr c) (Subalgebra.sub_mem _ hFr (hCr p))))
  have htop : (polyMap F G).range = ⊤ := by
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X]
    exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hsub i)
  intro P
  have : P ∈ (polyMap F G).range := htop ▸ Algebra.mem_top
  exact this

end RationalFibre

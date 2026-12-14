import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.PR.Residue
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.PR.Linear

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/PR/Rational.lean
-/

namespace RationalFibre.PR

open RationalFibre.Chart

universe u

variable {k : Type u} [Field k]



 
theorem lemmaPR [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G)
    (V : ValuationSubring (FunField k)) (hV : ∀ w ∈ baseField F, w ∈ V) (hG : (algebraMap (Poly2 k) (FunField k)) G ∉ V) :
    ∀ f ∈ V, ∃ φ ∈ baseField F, V.valuation (f - φ) < 1 := by
  have hk : ∀ c : k, algebraMap k (FunField k) c ∈ V := fun c =>
    hV _ ((baseField F).algebraMap_mem c)
  obtain ⟨l, hl⟩ := exists_good {V} (by
    intro W hW
    rw [Finset.mem_singleton] at hW
    subst hW
    exact ⟨hk, G, hG⟩)
  obtain ⟨hx, hyx⟩ := hl V (Finset.mem_singleton_self V)
  set σ := shear l with hσ
  set Θ := extF σ with hΘ
  set V' := V.comap Θ.toRingEquiv.toRingHom with hV'def
  set F' := σ.symm F with hF'
  set G' := σ.symm G with hG'
  have hσF : σ F' = F := σ.apply_symm_apply F
  have hσG : σ G' = G := σ.apply_symm_apply G
  have hK' : IsKeller F' G' := isKeller_shear (-l) hK
  have hV' : ∀ w ∈ baseField F', w ∈ V' := by
    intro w hw
    rw [ValuationSubring.mem_comap]
    show Θ w ∈ V
    have := mem_baseField_map σ hw
    rw [hσF] at this
    exact hV _ this
  have hG'V : (algebraMap (Poly2 k) (FunField k)) G' ∉ V' := by
    rw [ValuationSubring.mem_comap]
    show Θ ((algebraMap (Poly2 k) (FunField k)) G') ∉ V
    rw [hΘ, extF_algebraMap, hσG]
    exact hG
  have hx' : xF k ∉ V' := by
    rw [ValuationSubring.mem_comap]
    show Θ ((algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 0)) ∉ V
    rw [hΘ, extF_algebraMap, hσ, shear_apply, shearHom_X0]
    exact hx
  have hyx' : yF k / xF k ∈ V' := by
    rw [ValuationSubring.mem_comap]
    show Θ ((algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 1) / (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 0)) ∈ V
    rw [map_div₀, hΘ, extF_algebraMap, extF_algebraMap, hσ, shear_apply, shear_apply, shearHom_X0,
      shearHom_X1]
    exact hyx
  intro f hf
  have hf' : Θ.symm f ∈ V' := by
    rw [ValuationSubring.mem_comap]
    show Θ (Θ.symm f) ∈ V
    rw [AlgEquiv.apply_symm_apply]
    exact hf
  obtain ⟨φ', hφ', hval⟩ := lemmaPR_norm hK' V' hV' hG'V hx' hyx' _ hf'
  refine ⟨Θ φ', ?_, ?_⟩
  · have := mem_baseField_map σ hφ'
    rwa [hσF] at this
  · rw [hV'def, comap_val_lt_one] at hval
    have e : Θ.toRingEquiv (Θ.symm f - φ') = f - Θ φ' := by
      rw [map_sub]
      show Θ (Θ.symm f) - Θ φ' = f - Θ φ'
      rw [AlgEquiv.apply_symm_apply]
    rw [e] at hval
    exact hval


 
theorem pole_place_value [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G)
    (V : ValuationSubring (FunField k)) (hV : ∀ w ∈ baseField F, w ∈ V) (hG : (algebraMap (Poly2 k) (FunField k)) G ∉ V)
    (t : FunField k) :
    (t ∈ V ∧ ∃ a ∈ baseField F, V.valuation (t - a) < 1) ∨
      (t ∉ V ∧ t ≠ 0 ∧ V.valuation t⁻¹ < 1) := by
  by_cases ht : t ∈ V
  · exact Or.inl ⟨ht, lemmaPR hK V hV hG t ht⟩
  · right
    have ht0 : t ≠ 0 := fun h => ht (h ▸ V.zero_mem)
    have h1 : t⁻¹ ∈ V.nonunits := (V.inv_mem_nonunits_iff).2 (Or.inr ht)
    exact ⟨ht, ht0, V.mem_nonunits_iff.1 h1⟩

 
theorem poleSet_value [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G)
    {V : ValuationSubring (FunField k)} (hV : V ∈ poleSet F G) (t : FunField k) :
    (t ∈ V ∧ ∃ a ∈ baseField F, V.valuation (t - a) < 1) ∨
      (t ∉ V ∧ t ≠ 0 ∧ V.valuation t⁻¹ < 1) :=
  pole_place_value hK V hV.1 hV.2 t

end RationalFibre.PR

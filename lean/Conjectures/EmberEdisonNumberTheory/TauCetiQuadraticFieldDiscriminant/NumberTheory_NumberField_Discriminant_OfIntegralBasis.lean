import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/Discriminant/OfIntegralBasis.lean
-/

section

open Module Matrix
open scoped NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]



 
theorem discr_eq_of_integralBasis (c : Basis ι ℤ (𝓞 K)) :
    Algebra.discr ℚ (fun i => algebraMap (𝓞 K) K (c i)) = (NumberField.discr K : ℚ) := by
  rw [← discr_eq_discr K c, ← eq_intCast (algebraMap ℤ ℚ),
    ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K]
  congr 1
  ext i
  simp



 
theorem discr_eq_of_basis_isIntegral_of_span_eq_top (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i))
    (hspan : Submodule.span ℤ (Set.range fun i => (⟨b i, hb i⟩ : 𝓞 K)) = ⊤) :
    Algebra.discr ℚ (b : ι → K) = (NumberField.discr K : ℚ) := by
  
  
  have hli : LinearIndependent ℤ fun i => (⟨b i, hb i⟩ : 𝓞 K) :=
    .of_comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
      (b.linearIndependent.restrict_scalars' ℤ)
  
  convert discr_eq_of_integralBasis (Basis.mk hli hspan.ge) using 3 with i
  exact ((congrArg (algebraMap (𝓞 K) K) (Basis.mk_apply hli hspan.ge i)).trans
    (RingOfIntegers.map_mk (b i) (hb i))).symm


 
theorem abs_discr_eq_of_basis_isIntegral_of_span_eq_top
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i))
    (hspan : Submodule.span ℤ (Set.range fun i => (⟨b i, hb i⟩ : 𝓞 K)) = ⊤) :
    |(NumberField.discr K : ℚ)| = |Algebra.discr ℚ (b : ι → K)| := by
  rw [discr_eq_of_basis_isIntegral_of_span_eq_top b hb hspan]




 
theorem discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i))
    (hspan : Submodule.span ℤ (Set.range fun i => (⟨b i, hb i⟩ : 𝓞 K)) = ⊤)
    {d : ℤ} (hd : Algebra.discr ℚ (b : ι → K) = (d : ℚ)) :
    NumberField.discr K = d :=
  Int.cast_injective (α := ℚ) <|
    (discr_eq_of_basis_isIntegral_of_span_eq_top b hb hspan).symm.trans hd



 
theorem natAbs_discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i))
    (hspan : Submodule.span ℤ (Set.range fun i => (⟨b i, hb i⟩ : 𝓞 K)) = ⊤)
    {d : ℤ} (hd : Algebra.discr ℚ (b : ι → K) = (d : ℚ)) :
    (NumberField.discr K).natAbs = d.natAbs := by
  rw [discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int b hb hspan hd]

end NumberField

section Index

open NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]




 
theorem Submodule.discr_eq_cardQuot_sq_mul_discr (L : Submodule ℤ (𝓞 K)) (b : Basis ι ℤ L)
    (hcard : Fintype.card ι = finrank ℤ (𝓞 K)) :
    Algebra.discr ℚ (fun i => algebraMap (𝓞 K) K (b i : 𝓞 K)) =
      (L.cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
  let bK : Basis ι ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex
    (Fintype.equivOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex]; exact hcard.symm))
  
  have hdet : (L.cardQuot : ℚ) ^ 2 = (bK.det fun i => (b i : 𝓞 K) : ℚ) ^ 2 := by
    have h : (bK.det fun i => (b i : 𝓞 K)).natAbs = L.cardQuot :=
      Submodule.natAbs_det_basis_change bK L b
    rw [← h]
    simp
  
  have hv : (fun i => algebraMap (𝓞 K) K (b i : 𝓞 K)) =
      (fun i => algebraMap (𝓞 K) K (bK i)) ᵥ*
        ((bK.toMatrix fun i => (b i : 𝓞 K)).map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) := by
    funext j
    rw [← congrFun (bK.toMatrix_map_vecMul fun i => (b i : 𝓞 K)) j]
    simp [Matrix.vecMul, dotProduct, map_sum, algebraMap_int_eq, map_intCast]
  rw [hv, Algebra.discr_of_matrix_vecMul, discr_eq_of_integralBasis bK, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, hdet]
  simp [Basis.det_apply]

end Index

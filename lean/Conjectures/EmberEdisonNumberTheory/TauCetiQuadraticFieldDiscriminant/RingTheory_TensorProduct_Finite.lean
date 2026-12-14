import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.Free

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/TensorProduct/Finite.lean
-/

section

open TensorProduct

namespace Module.Finite

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [Module S M] [IsScalarTower R S M] [AddCommMonoid N] [Module R N]

 
instance tensor [Module.Finite S M] [Module.Finite R N] : Module.Finite S (M ⊗[R] N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R N
  exact .of_surjective ((AlgebraTensorModule.lTensor S M f) ∘ₗ
    (TensorProduct.piScalarRight R S M (Fin n)).symm.toLinearMap)
    ((LinearMap.lTensor_surjective M hf).comp (LinearEquiv.surjective _))



 
theorem of_tensorProduct_left [Module.Free R N] [Nontrivial N]
    (h : Module.Finite R (M ⊗[R] N)) : Module.Finite R M := by
  let b := Module.Free.chooseBasis R N
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex R N) := b.index_nonempty
  have hsurj : Function.Surjective (b.coord i) := fun r ↦ ⟨r • b i, by simp⟩
  exact .of_surjective ((TensorProduct.rid R M).toLinearMap ∘ₗ LinearMap.lTensor M (b.coord i))
    ((TensorProduct.rid R M).surjective.comp (LinearMap.lTensor_surjective M hsurj))

 
theorem of_tensorProduct_self [Module.Free R M] (h : Module.Finite R (M ⊗[R] M)) :
    Module.Finite R M := by
  obtain hM | hM := subsingleton_or_nontrivial M
  · infer_instance
  · exact of_tensorProduct_left h


 
theorem of_baseChange {R S N : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    [Nontrivial S] [AddCommMonoid N] [Module R N] [Module.Free R N]
    (h : Module.Finite S (S ⊗[R] N)) : Module.Finite R N := by
  let b := Module.Free.chooseBasis R N
  have := Module.Finite.finite_basis (Algebra.TensorProduct.basis S b)
  exact Module.Finite.of_basis b

end Module.Finite

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adjusted module headers and imports.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Dimension/IsQuadraticExtension.lean
-/

section

section GeneratorExistence

variable (K L : Type*) [CommSemiring K] [StrongRankCondition K]



 
theorem Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap [Semiring L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] : ∃ θ : L, θ ∉ Set.range (algebraMap K L) := by
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two K L
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  by_contra! h
  have h1 : Module.finrank K L = 1 :=
    Module.finrank_of_bijective_algebraMap ⟨FaithfulSMul.algebraMap_injective K L, h⟩
  omega

end GeneratorExistence

variable (K L : Type*) [Field K]


 
theorem TauCeti.linearIndependent_one_iff_notMem_range_algebraMap [Semiring L] [Algebra K L]
    {θ : L} : LinearIndependent K ![(1 : L), θ] ↔ θ ∉ Set.range (algebraMap K L) := by
  let _ : Ring L := Algebra.semiringToRing K
  refine ⟨fun h ⟨a, ha⟩ ↦ (LinearIndependent.pair_iff' (h.ne_zero 0)).mp h a ?_, fun hθ ↦ ?_⟩
  · simp [← ha, Algebra.smul_def]
  have : Nontrivial L := nontrivial_of_ne θ (algebraMap K L 0) fun h ↦ hθ ⟨0, h.symm⟩
  exact (LinearIndependent.pair_iff' one_ne_zero).mpr fun a ha ↦
    hθ ⟨a, by rwa [Algebra.algebraMap_eq_smul_one]⟩

namespace TauCeti

 
noncomputable def quadraticExtensionBasis [Semiring L] [Algebra K L] {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) (hfin : Module.finrank K L = 2) :
    Module.Basis (Fin 2) K L := by
  let _ : Ring L := Algebra.semiringToRing K
  exact basisOfLinearIndependentOfCardEqFinrank (b := ![1, x])
    ((linearIndependent_one_iff_notMem_range_algebraMap K L).mpr hx) (by simp [hfin])

@[simp]
theorem quadraticExtensionBasis_zero [Semiring L] [Algebra K L] {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) (hfin : Module.finrank K L = 2) :
    quadraticExtensionBasis K L hx hfin 0 = 1 := by
  simp [quadraticExtensionBasis]

@[simp]
theorem quadraticExtensionBasis_one [Semiring L] [Algebra K L] {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) (hfin : Module.finrank K L = 2) :
    quadraticExtensionBasis K L hx hfin 1 = x := by
  simp [quadraticExtensionBasis]

end TauCeti




 
theorem Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul [Semiring L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) (x : L) :
    ∃ a b : K, x = algebraMap K L b + algebraMap K L a * θ := by
  let b := TauCeti.quadraticExtensionBasis K L hθ (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  refine ⟨b.repr x 1, b.repr x 0, ?_⟩
  conv_lhs => rw [← b.sum_repr x]
  simp [b, Fin.sum_univ_two, Algebra.smul_def]



 
theorem Algebra.IsQuadraticExtension.exists_ne_zero_eq_algebraMap_add_algebraMap_mul [Semiring L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] {θ θ' : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) (hθ' : θ' ∉ Set.range (algebraMap K L)) :
    ∃ a b : K, a ≠ 0 ∧ θ' = algebraMap K L b + algebraMap K L a * θ := by
  obtain ⟨a, b, hab⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul K L hθ θ'
  refine ⟨a, b, ?_, hab⟩
  rintro rfl
  exact hθ' ⟨b, by simp [hab]⟩

end

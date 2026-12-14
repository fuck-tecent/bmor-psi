import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightAbsolute
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightPolynomial
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.MvHasseDeriv

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.BoxMonomial
section

open Finsupp

noncomputable section

namespace MvPolynomial

section Monomials

variable {σ : Type*} [Fintype σ] {d : σ → ℕ}

def boxMonomial (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (I j : ℕ)

@[simp]
theorem boxMonomial_apply (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) (j : σ) :
    boxMonomial d I j = (I j : ℕ) := rfl

theorem boxMonomial_le (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) (j : σ) :
    boxMonomial d I j ≤ d j := by
  simpa using Nat.lt_succ_iff.mp (I j).isLt

theorem boxMonomial_injective : Function.Injective (boxMonomial d) := by
  intro I J h
  funext j
  exact Fin.ext (by simpa using congrFun (congrArg (⇑) h) j)

theorem exists_boxMonomial_eq {ν : σ →₀ ℕ} (h : ∀ j, ν j ≤ d j) :
    ∃ I : ∀ j, Fin (d j + 1), boxMonomial d I = ν := by
  refine ⟨fun j ↦ ⟨ν j, Nat.lt_succ_of_le (h j)⟩, ?_⟩
  ext j
  simp

theorem mem_range_boxMonomial_of_mem_support {R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    (hP : ∀ j, P.degreeOf j ≤ d j) {ν : σ →₀ ℕ} (hν : ν ∈ P.support) :
    ν ∈ Set.range (boxMonomial d) :=
  exists_boxMonomial_eq fun j ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)

omit [Fintype σ] in

theorem hasseDeriv_eq_zero_of_lt {R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {j : σ}
    {μ : σ →₀ ℕ} (h : P.degreeOf j < μ j) : hasseDeriv μ P = 0 := by
  classical
  rw [hasseDeriv_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmj : m j < μ j := lt_of_le_of_lt (degreeOf_le_iff.mp le_rfl m hm) h
  rw [prod_choose_eq_zero (fun hle ↦ absurd (hle j) (by omega))]
  simp

end Monomials

section OfBox

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K] {d : σ → ℕ}

def ofBox (d : σ → ℕ) : ((∀ j, Fin (d j + 1)) → K) →ₗ[K] MvPolynomial σ K :=
  ∑ I : (∀ j, Fin (d j + 1)), (monomial (boxMonomial d I)).comp (LinearMap.proj I)

theorem ofBox_apply (x : (∀ j, Fin (d j + 1)) → K) :
    ofBox d x = ∑ I : (∀ j, Fin (d j + 1)), monomial (boxMonomial d I) (x I) := by
  simp [ofBox, LinearMap.sum_apply]

@[simp]
theorem coeff_ofBox (x : (∀ j, Fin (d j + 1)) → K) (I : ∀ j, Fin (d j + 1)) :
    (ofBox d x).coeff (boxMonomial d I) = x I := by
  classical
  rw [ofBox_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single I ?_ (by simp)]
  · simp [coeff_monomial]
  · intro J _ hJ
    rw [coeff_monomial]
    exact ite_eq_right fun h ↦ absurd (boxMonomial_injective h) hJ

theorem coeff_ofBox_of_not_le (x : (∀ j, Fin (d j + 1)) → K) {ν : σ →₀ ℕ}
    (hν : ¬ ∀ j, ν j ≤ d j) : (ofBox d x).coeff ν = 0 := by
  classical
  rw [ofBox_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have hne : boxMonomial d I ≠ ν := fun h ↦ hν (h ▸ boxMonomial_le d I)
  simp [coeff_monomial, hne]

theorem degreeOf_ofBox_le (x : (∀ j, Fin (d j + 1)) → K) (j : σ) :
    (ofBox d x).degreeOf j ≤ d j := by
  rw [degreeOf_le_iff]
  intro ν hν
  by_contra h
  exact (mem_support_iff.mp hν) (coeff_ofBox_of_not_le x fun hle ↦ h (hle j))

theorem ofBox_coeff (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    ofBox d (fun I ↦ P.coeff (boxMonomial d I)) = P := by
  refine MvPolynomial.ext _ _ fun ν ↦ ?_
  by_cases hν : ∀ j, ν j ≤ d j
  · obtain ⟨I, rfl⟩ := exists_boxMonomial_eq hν
    exact coeff_ofBox _ I
  · rw [coeff_ofBox_of_not_le _ hν]
    by_contra h
    exact hν fun j ↦
      le_trans (degreeOf_le_iff.mp le_rfl ν (mem_support_iff.mpr (Ne.symm h))) (hP j)

theorem ofBox_injective : Function.Injective (ofBox (K := K) (σ := σ) d) := by
  intro x y h
  funext I
  rw [← coeff_ofBox x I, h, coeff_ofBox]

end OfBox

section Row

variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]

def hasseDerivRow (d : σ → ℕ) (α : σ → R) (μ : σ →₀ ℕ) : (∀ j, Fin (d j + 1)) → R :=
  fun I ↦ ((μ.prod fun j k ↦ (I j : ℕ).choose k : ℕ) : R) * ∏ j, α j ^ ((I j : ℕ) - μ j)

theorem hasseDerivRow_eq_prod (d : σ → ℕ) (α : σ → R) (μ : σ →₀ ℕ) (I : ∀ j, Fin (d j + 1)) :
    hasseDerivRow d α μ I
      = ∏ j, (((I j : ℕ).choose (μ j) : ℕ) : R) * α j ^ ((I j : ℕ) - μ j) := by
  classical
  rw [hasseDerivRow, Finset.prod_mul_distrib]
  congr 1
  rw [← Nat.cast_prod]
  congr 1
  exact Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)

end Row

section Height

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
  {d : σ → ℕ}

theorem mulHeight_eq_mulHeight_coeff_box (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    P.mulHeight = Height.mulHeight fun I : (∀ j, Fin (d j + 1)) ↦ P.coeff (boxMonomial d I) :=
  Finsupp.mulHeight_eq_mulHeight_comp _ (boxMonomial d) boxMonomial_injective
    fun _ ha ↦ mem_range_boxMonomial_of_mem_support hP ha

end Height

section Absolute

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [NumberField K] {d : σ → ℕ}

theorem absMulHeight_coeff_box (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    NumberField.absMulHeight (fun I : (∀ j, Fin (d j + 1)) ↦ P.coeff (boxMonomial d I))
      = P.mulHeight ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [NumberField.absMulHeight_eq, mulHeight_eq_mulHeight_coeff_box P hP]

end Absolute

section Acceptance

example {σ : Type*} [Fintype σ] [DecidableEq σ] (d : σ → ℕ) :
    Fintype.card (∀ j, Fin (d j + 1)) = ∏ j, (d j + 1) := by simp

example {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R] (d : σ → ℕ) (α : σ → R)
    (I : ∀ j, Fin (d j + 1)) : hasseDerivRow d α 0 I = ∏ j, α j ^ (I j : ℕ) := by
  simp [hasseDerivRow]

example : hasseDeriv (Finsupp.single (0 : Fin 1) 1) (X 0 : MvPolynomial (Fin 1) ℚ) = 1 := by
  rw [X, hasseDeriv_monomial]
  simp

end Acceptance

end MvPolynomial

end

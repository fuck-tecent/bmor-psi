import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.BoxMonomial
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.CountingVolume
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PolynomialIndex

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.IndexConditions
section

noncomputable section

open scoped ENNReal

namespace MvPolynomial

section Conditions

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

theorem eval_hasseDeriv_eq_sum {d : σ → ℕ} {Q : MvPolynomial σ R} (hQ : ∀ j, Q.degreeOf j ≤ d j)
    (α : σ → R) (μ : σ →₀ ℕ) :
    eval α (hasseDeriv μ Q)
      = ∑ I : (∀ j, Fin (d j + 1)), hasseDerivRow d α μ I * Q.coeff (boxMonomial d I) := by
  classical
  set w : (σ →₀ ℕ) → R := fun ν ↦
    ((μ.prod fun j k ↦ (ν j).choose k : ℕ) : R) * (∏ j, α j ^ (ν j - μ j)) * Q.coeff ν with hw
  have hL : eval α (hasseDeriv μ Q) = ∑ ν ∈ Q.support, w ν := by
    rw [hasseDeriv_apply, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [eval_monomial, hw]
    have hprod : ((ν - μ).prod fun j e ↦ α j ^ e) = ∏ j, α j ^ (ν j - μ j) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Finsupp.tsub_apply]
    rw [hprod]
    ring
  have hR : ∑ I : (∀ j, Fin (d j + 1)), w (boxMonomial d I) = ∑ ν ∈ Q.support, w ν := by
    rw [← Finset.sum_image (g := boxMonomial d) (f := w) fun a _ b _ h ↦ boxMonomial_injective h]
    refine (Finset.sum_subset (fun ν hν ↦ ?_) fun ν _ hν ↦ ?_).symm
    · obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hQ hν
      exact Finset.mem_image.mpr ⟨I, Finset.mem_univ I, rfl⟩
    · simp [hw, notMem_support_iff.mp hν]
  rw [hL, ← hR]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [hw, hasseDerivRow]
  simp only [boxMonomial_apply]

omit [Fintype σ] [DecidableEq σ] in

theorem degreeOf_map_le {S : Type*} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) (j : σ) :
    (P.map f).degreeOf j ≤ P.degreeOf j := by
  rw [degreeOf_le_iff]
  exact fun ν hν ↦ degreeOf_le_iff.mp le_rfl ν (support_map_subset f P hν)

end Conditions

section Index

variable {σ : Type*} {R : Type*} [CommRing R]

theorem le_index_of_forall_eval_eq_zero (d : σ → ℝ) (α : σ → R) (P : MvPolynomial σ R) {t : ℝ}
    (h : ∀ μ : σ →₀ ℕ, (μ.sum fun j k ↦ (k : ℝ) / d j) < t → eval α (hasseDeriv μ P) = 0) :
    ENNReal.ofReal t ≤ index d α P :=
  le_index d fun μ hμ ↦ ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ hμ (h μ hlt))

end Index

section Counting

open MeasureTheory

variable {m : ℕ}

theorem sum_weight_boxMonomial (d : Fin m → ℕ) (I : ∀ j, Fin (d j + 1)) :
    ((boxMonomial d I).sum fun j k ↦ (k : ℝ) / (d j : ℝ))
      = ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) := by
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [boxMonomial_apply]

theorem card_boxOrder_le_card_latticePoints (d : Fin m → ℕ) (t : ℝ) :
    Fintype.card {I : ∀ j, Fin (d j + 1) // ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t}
      ≤ (latticePoints d t).card := by
  classical
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun I ↦ fun j ↦ ((I : ∀ j, Fin (d j + 1)) j : ℕ))
    (fun I _ ↦ mem_latticePoints.mpr ⟨fun j ↦ Nat.lt_succ_iff.mp (I.1 j).isLt, I.2.le⟩)
    fun I _ J _ h ↦ Subtype.ext (funext fun j ↦ Fin.ext (congrFun h j))

end Counting

section Acceptance

example {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R] {d : σ → ℕ}
    {Q : MvPolynomial σ R} (hQ : ∀ j, Q.degreeOf j ≤ d j) (α : σ → R) :
    eval α Q
      = ∑ I : (∀ j, Fin (d j + 1)), (∏ j, α j ^ (I j : ℕ)) * Q.coeff (boxMonomial d I) := by
  have h := eval_hasseDeriv_eq_sum hQ α 0
  rw [hasseDeriv_zero_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun I _ ↦ by simp [hasseDerivRow]

example {σ : Type*} {R : Type*} [CommRing R] {d : σ → ℕ} {Q : MvPolynomial σ R}
    (hQ : ∀ j, Q.degreeOf j ≤ d j) {μ : σ →₀ ℕ} {j : σ} (hj : d j < μ j) (α : σ → R) :
    eval α (hasseDeriv μ Q) = 0 := by
  rw [hasseDeriv_eq_zero_of_lt (lt_of_le_of_lt (hQ j) hj), map_zero]

end Acceptance

end MvPolynomial

end

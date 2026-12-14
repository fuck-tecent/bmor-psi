import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.BoxMonomial
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PolynomialIndex

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.IndexRename
section

open Finsupp Function

open scoped ENNReal

namespace MvPolynomial

section Rename

variable {σ τ R : Type*} [CommSemiring R] {e : σ → τ}

omit [CommSemiring R] in

theorem exists_ne_zero_notMem_range {n : τ →₀ ℕ}
    (hn : ¬ ((n.support : Set τ) ⊆ Set.range e)) : ∃ j, n j ≠ 0 ∧ j ∉ Set.range e := by
  by_contra h
  refine hn fun j hj ↦ ?_
  by_contra hjr
  exact h ⟨j, Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hj), hjr⟩

theorem coeff_rename_eq_zero_of_not_subset {P : MvPolynomial σ R} {n : τ →₀ ℕ}
    (hn : ¬ ((n.support : Set τ) ⊆ Set.range e)) : (rename e P).coeff n = 0 := by
  classical
  refine coeff_rename_eq_zero _ _ _ fun u hu ↦ absurd (fun t ht ↦ ?_) hn
  rw [← hu] at ht
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (mapDomain_support (Finset.mem_coe.mp ht))
  exact ⟨a, rfl⟩

theorem hasseDeriv_rename (he : Injective e) (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv (μ.mapDomain e) (rename e P) = rename e (hasseDeriv μ P) := by
  classical
  refine MvPolynomial.ext _ _ fun n ↦ ?_
  by_cases hn : (n.support : Set τ) ⊆ Set.range e
  · obtain ⟨n', rfl⟩ : ∃ n' : σ →₀ ℕ, n'.mapDomain e = n :=
      ⟨comapDomain e n (he.injOn), mapDomain_comapDomain e he n hn⟩
    rw [hasseDeriv_coeff, coeff_rename_mapDomain _ he, hasseDeriv_coeff,
      ← mapDomain_add, coeff_rename_mapDomain _ he]
    congr 1
    rw [Finsupp.prod_mapDomain_index_inj he]
    exact congrArg _ (Finsupp.prod_congr fun j _ ↦
      congrArg (fun t ↦ (t + μ j).choose (μ j)) (Finsupp.mapDomain_apply_of_injective he n' j))
  · obtain ⟨j, hj, hjr⟩ := exists_ne_zero_notMem_range hn
    have hns : ¬ (((n + μ.mapDomain e).support : Set τ) ⊆ Set.range e) := fun hs ↦
      hjr (hs (by simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]; omega))
    rw [hasseDeriv_coeff, coeff_rename_eq_zero_of_not_subset hns, mul_zero,
      coeff_rename_eq_zero_of_not_subset hn]

theorem degreeOf_rename_eq_zero {j : τ} (hj : j ∉ Set.range e) (P : MvPolynomial σ R) :
    (rename e P).degreeOf j = 0 := by
  rw [← Nat.le_zero, degreeOf_le_iff]
  intro ν hν
  by_contra hc
  refine absurd ?_ hj
  have hsub : (ν.support : Set τ) ⊆ Set.range e := by
    by_contra hs
    exact absurd (coeff_rename_eq_zero_of_not_subset hs) (mem_support_iff.mp hν)
  exact hsub (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by omega)))

theorem hasseDeriv_rename_eq_zero {ρ : τ →₀ ℕ} {j : τ} (hj : ρ j ≠ 0) (hrange : j ∉ Set.range e)
    (P : MvPolynomial σ R) : hasseDeriv ρ (rename e P) = 0 := by
  refine MvPolynomial.ext _ _ fun n ↦ ?_
  have hns : ¬ (((n + ρ).support : Set τ) ⊆ Set.range e) := fun hs ↦
    hrange (hs (by simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]; omega))
  rw [hasseDeriv_coeff, coeff_rename_eq_zero_of_not_subset hns, mul_zero]
  simp

end Rename

section IndexRename

variable {σ τ R : Type*} [CommRing R] {e : σ → τ}

omit [CommRing R] in

theorem sum_mapDomain_div (he : Injective e) (d : τ → ℝ) (μ : σ →₀ ℕ) :
    ((μ.mapDomain e).sum fun j k ↦ (k : ℝ) / d j) = μ.sum fun j k ↦ (k : ℝ) / d (e j) :=
  sum_mapDomain_index_inj he

theorem index_rename (he : Injective e) (d : τ → ℝ) (ξ : τ → R) (Q : MvPolynomial σ R) :
    index d ξ (rename e Q) = index (fun j ↦ d (e j)) (fun j ↦ ξ (e j)) Q := by
  classical
  refine le_antisymm (le_iInf fun μ ↦ le_iInf fun hμ ↦ ?_) (le_index d fun ρ hρ ↦ ?_)
  · refine le_of_le_of_eq (index_le d (μ := μ.mapDomain e) ?_) (by rw [sum_mapDomain_div he])
    rwa [hasseDeriv_rename he, eval_rename]
  · by_cases hs : (ρ.support : Set τ) ⊆ Set.range e
    · obtain ⟨μ, rfl⟩ : ∃ μ : σ →₀ ℕ, μ.mapDomain e = ρ :=
        ⟨comapDomain e ρ (he.injOn), mapDomain_comapDomain e he ρ hs⟩
      rw [sum_mapDomain_div he]
      refine index_le (fun j ↦ d (e j)) ?_
      rwa [hasseDeriv_rename he, eval_rename] at hρ
    · obtain ⟨j, hj, hjr⟩ := exists_ne_zero_notMem_range hs
      exact absurd (by rw [hasseDeriv_rename_eq_zero hj hjr, map_zero]) hρ

end IndexRename

section Shapes

variable {σ R : Type*} [CommRing R] (d : σ → ℝ)

theorem index_neg (α : σ → R) (P : MvPolynomial σ R) : index d α (-P) = index d α P := by
  have h : ∀ Q : MvPolynomial σ R, index d α (-Q) ≤ index d α Q := fun Q ↦
    le_index d fun μ hμ ↦ index_le d (μ := μ)
      (by rw [map_neg, map_neg]; exact neg_ne_zero.mpr hμ)
  refine le_antisymm (h P) ?_
  have hb := h (-P)
  rwa [neg_neg] at hb

theorem le_index_sum (hd : ∀ j, 0 ≤ d j) (α : σ → R) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) {c : ℝ≥0∞} (h : ∀ a ∈ s, c ≤ index d α (f a)) :
    c ≤ index d α (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [index_zero, le_top]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (le_min (h a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)))
        (le_index_add d hd α _ _)

theorem index_prod [NoZeroDivisors R] [Nontrivial R] (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    index d α (∏ a ∈ s, f a) = ∑ a ∈ s, index d α (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [index_eq_weightedOrder d hd, map_one, weightedOrder_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, index_mul d hd, ih]

end Shapes

section Card

variable {σ R : Type*} [Fintype σ] [CommRing R] {d : σ → ℝ}

theorem index_le_card (hd : ∀ j, 0 < d j) {P : MvPolynomial σ R} (hP : P ≠ 0)
    (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ d j) (α : σ → R) :
    index d α P ≤ (Fintype.card σ : ℝ≥0∞) := by
  classical
  have ht : taylorAt α P ≠ 0 := fun h ↦ hP (taylorAt_eq_zero_iff.mp h)
  obtain ⟨μ, hμ⟩ : ∃ μ, (taylorAt α P).coeff μ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ht (MvPolynomial.ext _ _ fun ν ↦ by simp [hc ν])
  have hne : eval α (hasseDeriv μ P) ≠ 0 := by rwa [← coeff_taylorAt]
  have hbound : ∀ j, (μ j : ℝ) ≤ d j := fun j ↦ by
    by_contra hlt
    exact hne (by rw [hasseDeriv_eq_zero_of_lt (j := j)
      (by exact_mod_cast lt_of_le_of_lt (hdeg j) (not_le.mp hlt)), map_zero])
  refine le_trans (index_le d hne) ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (μ.sum fun j k ↦ (k : ℝ) / d j) = ∑ j ∈ μ.support, (μ j : ℝ) / d j := rfl
    _ ≤ ∑ _j ∈ μ.support, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ (div_le_one (hd j)).mpr (hbound j)
    _ ≤ (Fintype.card σ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_univ μ.support

end Card

end MvPolynomial

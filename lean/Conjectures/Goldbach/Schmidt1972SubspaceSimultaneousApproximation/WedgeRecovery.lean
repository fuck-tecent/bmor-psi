import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.WedgeForm

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.WedgeRecovery
section

open Finset Module

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} {N : ℕ}

theorem image_setOf_lt_eq_range {α : Type*} (x : Fin N → α) {k : ℕ} (hk : k ≤ N) :
    x '' {j : Fin N | (j : ℕ) < k} = Set.range fun i : Fin k ↦ x (Fin.castLE hk i) := by
  ext u
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castLE hk i, by simp, rfl⟩

theorem finrank_span_image_setOf_lt_le (x : Fin N → ι → K) {k : ℕ} (hk : k ≤ N) :
    finrank K (span K (x '' {j : Fin N | (j : ℕ) < k})) ≤ k := by
  rw [image_setOf_lt_eq_range x hk]
  simpa [Set.finrank] using finrank_range_le_card (R := K) fun i : Fin k ↦ x (Fin.castLE hk i)

theorem span_image_setOf_lt_ne_top [Fintype ι] (x : Fin (Fintype.card ι) → ι → K) {k : ℕ}
    (hk : k < Fintype.card ι) : span K (x '' {j | (j : ℕ) < k}) ≠ ⊤ := by
  intro htop
  have h := finrank_span_image_setOf_lt_le x hk.le
  rw [htop, finrank_top, finrank_fintype_fun_eq_card] at h
  omega

theorem span_image_add_sum_smul_eq (x : Fin N → ι → K) (ξ : Fin N → Fin N → K) (k : ℕ) :
    span K ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) '' {j | (j : ℕ) < k})
      = span K (x '' {j | (j : ℕ) < k}) := by
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l with hy
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨j, hj, rfl⟩
    refine add_mem (subset_span ⟨j, hj, rfl⟩) (sum_mem fun l hl ↦ ?_)
    rw [Finset.mem_Iio] at hl
    have hlk : (l : ℕ) < k := lt_trans (Fin.lt_def.1 hl) hj
    exact smul_mem _ _ (subset_span ⟨l, hlk, rfl⟩)
  · have key : ∀ m : ℕ, ∀ j : Fin N, (j : ℕ) < m → (j : ℕ) < k →
        x j ∈ span K (y '' {j | (j : ℕ) < k}) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hjm hjk
        have hxj : x j = y j - ∑ l ∈ Finset.Iio j, ξ j l • x l := by simp [hy]
        rw [hxj]
        refine sub_mem (subset_span ⟨j, hjk, rfl⟩) (sum_mem fun l hl ↦ ?_)
        rw [Finset.mem_Iio] at hl
        have hlj : (l : ℕ) < (j : ℕ) := Fin.lt_def.1 hl
        exact smul_mem _ _ (ih l (by omega) (by omega))
    rintro _ ⟨j, hj, rfl⟩
    exact key (j + 1) j (by omega) hj

end Submodule

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

noncomputable def recoverSpan (p : ℕ) (U : Submodule K (Set.powersetCard ι p → K)) :
    Submodule K (ι → K) :=
  Submodule.span K {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ U}

theorem recoverSpan_wedgeSpan {x : Fin (Fintype.card ι) → ι → K} (hx : LinearIndependent K x)
    {k p : ℕ} (h : k + p = Fintype.card ι) :
    recoverSpan p (wedgeSpan k p x) = Submodule.span K (x '' {j | (j : ℕ) < k}) := by
  have hset : {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        plucker p ω ∈ wedgeSpan k p x}
      = (Submodule.span K (x '' {j | (j : ℕ) < k}) : Set (ι → K)) :=
    Set.ext fun u ↦ (mem_span_iff_forall_plucker_mem_wedgeSpan hx h u).symm
  rw [recoverSpan, hset, Submodule.span_eq]

end exteriorPower

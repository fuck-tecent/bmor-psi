import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.ApproximationClass
import Mathlib.NumberTheory.Height.NumberField

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.IndependentHeights
section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

def IsHeightIndependent (L M : ℝ) (β : ℕ → K) : Prop :=
  L ≤ logHeight₁ (β 0) ∧ ∀ j, M * logHeight₁ (β j) ≤ logHeight₁ (β (j + 1))

theorem exists_mem_lt_logHeight₁ {X : Set K} (hX : X.Infinite) (C : ℝ) :
    ∃ x ∈ X, C < logHeight₁ x := by
  by_contra h
  push Not at h
  exact hX ((NumberField.finite_setOfPred_logHeight₁_le K C).subset fun x hx ↦ h x hx)

theorem exists_isHeightIndependent_comp {ι : Type*} (g : ι → K) {X : Set ι}
    (hX : ∀ C : ℝ, ∃ x ∈ X, C < logHeight₁ (g x)) (L M : ℝ) :
    ∃ x : ℕ → ι, (∀ j, x j ∈ X) ∧ IsHeightIndependent L M fun j ↦ g (x j) := by
  choose y hyX hy using hX
  refine ⟨fun j ↦ Nat.rec (motive := fun _ ↦ ι) (y L)
    (fun _ prev ↦ y (M * logHeight₁ (g prev))) j, fun j ↦ ?_, (hy L).le, fun j ↦ (hy _).le⟩
  cases j with
  | zero => exact hyX L
  | succ j => exact hyX _

theorem exists_isHeightIndependent {X : Set K} (hX : X.Infinite) (L M : ℝ) :
    ∃ β : ℕ → K, (∀ j, β j ∈ X) ∧ IsHeightIndependent L M β :=
  exists_isHeightIndependent_comp id (exists_mem_lt_logHeight₁ hX) L M

theorem IsHeightIndependent.strictMono_logHeight₁ {L M : ℝ} {β : ℕ → K}
    (hβ : IsHeightIndependent L M β) (hL : 0 < L) (hM : 1 < M) :
    StrictMono fun j ↦ logHeight₁ (β j) := by
  have hpos : ∀ j, 0 < logHeight₁ (β j) := by
    intro j
    induction j with
    | zero => exact lt_of_lt_of_le hL hβ.1
    | succ j ih => exact lt_of_lt_of_le (by nlinarith) (hβ.2 j)
  exact strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (by nlinarith [hpos j]) (hβ.2 j)

theorem IsHeightIndependent.injective {L M : ℝ} {β : ℕ → K} (hβ : IsHeightIndependent L M β)
    (hL : 0 < L) (hM : 1 < M) : Function.Injective β :=
  fun _ _ hij ↦ (hβ.strictMono_logHeight₁ hL hM).injective (congrArg logHeight₁ hij)

theorem exists_cellIndex_eq_and_isHeightIndependent {A : Type*} [Fintype A] (φ : A → K → ℝ)
    {X : Set K} (hX : X.Infinite) (hφ0 : ∀ a, ∀ x ∈ X, 0 ≤ φ a x) (hφ1 : ∀ x ∈ X, ∑ a, φ a x ≤ 1)
    (N : ℕ) (L M : ℝ) :
    ∃ c : A → ℕ, (∑ a, c a ≤ N) ∧ ∃ β : ℕ → K, (∀ j, β j ∈ X) ∧
      (∀ j, Real.cellIndex N (fun a ↦ φ a (β j)) = c) ∧ IsHeightIndependent L M β := by
  obtain ⟨c, hc, hinf⟩ := hX.exists_cellIndex_eq φ hφ0 hφ1 N
  obtain ⟨β, hβX, hβ⟩ := exists_isHeightIndependent hinf L M
  exact ⟨c, hc, β, fun j ↦ (hβX j).1, fun j ↦ (hβX j).2, hβ⟩

theorem exists_fin_le_logHeight₁ {X : Set K} (hX : X.Infinite) (L M : ℝ) (m : ℕ) :
    ∃ β : Fin (m + 1) → K, (∀ j, β j ∈ X) ∧ L ≤ logHeight₁ (β 0) ∧
      ∀ j : Fin m, M * logHeight₁ (β j.castSucc) ≤ logHeight₁ (β j.succ) := by
  obtain ⟨β, hβX, hβ0, hβs⟩ := exists_isHeightIndependent hX L M
  refine ⟨fun j ↦ β j, fun j ↦ hβX _, hβ0, fun j ↦ ?_⟩
  simpa [Fin.val_succ] using hβs j

example : ∃ β : ℕ → ℚ, StrictMono fun j ↦ logHeight₁ (β j) := by
  obtain ⟨β, -, hβ⟩ := exists_isHeightIndependent (X := (Set.univ : Set ℚ)) Set.infinite_univ 1 2
  exact ⟨β, hβ.strictMono_logHeight₁ one_pos one_lt_two⟩

example : ¬ ∃ β : ℕ → ℚ, (∀ j, β j ∈ ({0, 1} : Set ℚ)) ∧ IsHeightIndependent 1 2 β := by
  rintro ⟨β, hβX, hβ0, -⟩
  have hzero : logHeight₁ (β 0) = 0 := by
    rcases hβX 0 with h | h <;> rw [h]
    · exact logHeight₁_zero
    · exact logHeight₁_one
  rw [hzero] at hβ0
  norm_num at hβ0

end NumberField
